import TwoAxisHelicoid.PaperCurvatureEscape
import TwoAxisHelicoid.CM4ThmII22
import TwoAxisHelicoid.CM1PropIII11

/-!
# Multigraphs on arbitrarily large physical annuli

In the unbounded-curvature branch, CM II supplies an initial graph on an actual
far ball disk and CM I extends it inside the same disk to any prescribed outer
physical scale. The input surface has only the raw paper hypotheses.

The output frame is chosen by CM II and retained by the extension. Different
centers and different requested scales are not asserted to share a frame.
In particular this is not yet an asymptotic helicoid or a proof of BB11a.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology Function
open scoped ContDiff Manifold RealInnerProductSpace

theorem paper_unbounded_curvature_large_multigraphs (s : PaperSurface)
    (unbounded : ¬ ∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q ≤ K)
    {ε : ℝ} {N : ℕ} (εp : 0 < ε) (Np : 0 < N)
    {L : ℝ} (Lp : 0 < L) (A : ℝ) :
    ∃ (p : s.carrier) (ρ₁ ρ₂ : ℝ)
      (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
      (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
      A ≤ ‖coordinateToEuclidean (s.position p)‖ ∧
      0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ L ≤ ρ₂ ∧
      AlmostFlatMultigraph (fun q => s.position q-s.position p)
        (surfaceCurvatureScale s.position) T Ψ u ρ₁ ρ₂ α N ε ∧
      InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N) := by
  obtain ⟨Ni,d,ω₁,εi,Ω,NNi,d1,ωd,εip,Ω1,extend⟩ :=
    cm1_theorem_0_3_of_propIII11 cm1_prop_III_1_1 N ε (by omega) εp
  have dp : 0 < d := lt_of_lt_of_le zero_lt_one d1
  have ωp : 1 < ω₁ := by linarith
  have Ωp : 0 < Ω := by linarith
  have Nip : 0 < Ni := lt_of_lt_of_le Np NNi
  obtain ⟨C,lo,hi,C1,_,_,_,initial⟩ := minimal_ball_disk_multigraph ωp εip Nip
  obtain ⟨B,_,disks⟩ := paper_centered_end_disks s
  let t := Ω*(L+1)
  have tp : 0 < t := mul_pos Ωp (by linarith)
  have Ωt : Ω < t := by dsimp [t]; nlinarith
  obtain ⟨p,r₀,rp,r1,far,value,control⟩ :=
    paper_unbounded_curvature_pairs s unbounded (lt_of_lt_of_le zero_lt_one C1) (max A (B+5*t))
  obtain ⟨R,bounds,pin,disk,transverse⟩ := disks t tp p ((le_max_right _ _).trans far)
  let X := coordinateToEuclidean ∘ s.position
  let V := connectedComponentIn (X ⁻¹' ball (X p) R) p
  let Y := fun q => s.position q-s.position p
  have curv (q : s.carrier) : surfaceCurvatureScale Y q = surfaceCurvatureScale s.position q :=
    surfaceCurvatureScale_sub s.regular_charts s.minimal p q
  have Rp : 0 < R := lt_trans (by positivity) bounds.1
  have margin : 3*r₀ < 2*(R/2) := by linarith [bounds.1]
  have val : 2 * surfaceCurvatureScale Y p ^ 2 = C ^ 2 / r₀ ^ 2 := by rwa [curv]
  have ctrl (q : s.carrier) (_ : q ∈ V)
      (near : dist (coordinateToEuclidean (Y q)) 0 ≤ r₀) :
      surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y p := by
    rw [curv,curv]
    apply control q
    simpa only [Y,map_sub,dist_zero_right,dist_eq_norm,sub_zero] using near
  obtain ⟨ρ,T,Ψ₀,u₀,α₀,ρp,ρsmall,_,graph₀,injective₀,maps₀,anchor⟩ :=
    initial s.carrier Y V (R/2) 2 disk p r₀ pin (sub_self _) rp margin val ctrl
  have originalGraph : AlmostFlatMultigraph Y (surfaceCurvatureScale s.position) T Ψ₀ u₀
      ρ (ω₁*ρ) α₀ Ni εi := by
    refine ⟨graph₀.orthogonal,graph₀.continuous,graph₀.graph,graph₀.smooth,graph₀.minimal,graph₀.gradient,?_⟩
    intro w hw
    have bound := graph₀.curvature w hw
    rwa [curv] at bound
  have outer : 2*ω₁*Ω*ρ < R := by
    have small : ω₁*ρ < r₀ := by
      have h := (lt_div_iff₀ (by linarith : 0 < ω₁)).mp ρsmall
      nlinarith
    have h := mul_lt_mul_of_pos_left small (mul_pos (by norm_num : (0 : ℝ) < 2) Ωp)
    nlinarith [bounds.1]
  have edge (q : s.carrier) (hq : q ∈ frontier V) : X q ∈ sphere (X p) R := by
    have h := disk.frontierOnSphere q hq
    simpa only [X,Function.comp_apply,Y,mem_sphere,dist_zero_right,map_sub,dist_eq_norm,
      sub_zero,show 2*(R/2)=R by ring] using h
  obtain ⟨Ψ,u,α,_,_,graph,maps,injective,_⟩ := extend s.carrier s.position
    s.closedEmbedding s.regular_charts s.minimal V p R ρ disk.openV pin Rp ρp disk.closedDisk
    (connectedComponentIn_subset _ _) edge transverse outer T Ψ₀ u₀ α₀ originalGraph
    (fun w hw => maps₀ hw) injective₀ anchor
  have innerOuter : d*ρ < R/Ω := by
    apply (lt_div_iff₀ Ωp).mpr
    have multiply := mul_le_mul_of_nonneg_right ωd (mul_nonneg Ωp.le ρp.le)
    nlinarith [outer]
  have large : L ≤ R/Ω := by
    apply (le_div_iff₀ Ωp).mpr
    dsimp [t] at bounds
    nlinarith [bounds.1,mul_pos Lp Ωp]
  exact ⟨p,d*ρ,R/Ω,T,Ψ,u,α,(le_max_left _ _).trans far,
    mul_pos dp ρp,innerOuter,large,graph,injective⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_unbounded_curvature_large_multigraphs
