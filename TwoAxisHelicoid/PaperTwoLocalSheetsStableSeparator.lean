import TwoAxisHelicoid.PaperClosestSheetStableSeparator
import TwoAxisHelicoid.PaperRegularCompactGreenSubdisk
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}


/-- Two different pieces of one connected embedded minimal surface enter the
small central ball. If the first is a disk cut out by the distant outer sphere,
there is an actual unbranched stable spanning disk in the complement crossing
the central ball, with its boundary outside the prescribed intermediate radius. -/
theorem actual_two_sheet_disk_stable_separator (emb : IsClosedEmbedding Y)
    (reg : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    (minim : ∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {c : E3} {R B a tol : ℝ} (ap : 0<a) (nearfar : 3*a<B) (outer : B<R) (tp : 0<tol)
    (tr : ∀ q : M,dist (coordinateToEuclidean (Y q)) c=R → ∃ p : M,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ, ⟪coordinateToEuclidean
        (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),c-coordinateToEuclidean (Y q)⟫≠0)
    (V : TopologicalSpace.Opens M) (insideV : MapsTo (coordinateToEuclidean ∘ Y) V (ball c R))
    (edge : ∀ m ∈ frontier (V : Set M), coordinateToEuclidean (Y m)∈sphere c R)
    (D : closedBall (0:ℂ) 1 ≃ₜ closure (V : Set M))
    (interiorV : ∀ z, z.val∈ball (0:ℂ) 1 ↔ (D z).val∈V)
    {p₁ p₂ : M} (p₁in : p₁∈V) (p₂out : p₂∉V)
    (first : coordinateToEuclidean (Y p₁)∈ball c a) (second : coordinateToEuclidean (Y p₂)∈ball c a)
    (path : ∀ p∈(V : Set M),Joined p₂ p) :
    let X := coordinateToEuclidean ∘ Y
    let Ω := ball c R \ range X
    ∃ ℓ : ℝ, 0<ℓ ∧ 3*ℓ<tol ∧
      ∃ h : IsTubeRegionBarrier (range X) Ω c R (6*ℓ) (tubeBarrier Ω (range X) c R (3*ℓ)),
        ∃ γ : freeLoop h.positive, IsSmoothEmbeddedLoop (E := E3) γ ∧
        (∀ θ, B-tol < dist (γ θ : E3) c) ∧
        ∃ (q : C(closedDisk,h.positive)) (Q : ℂ → h.positive),
          IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := E3)) h.smooth
            h.positive h.mem_positive) γ q ∧
          ∃ _ : SmoothDiskExtension (E := E3) q Q,
            (∀ z∈closedBall (0:ℂ) 1,tubeBarrier Ω (range X) c R (3*ℓ) (Q z)=1) ∧
            (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : E3)) z) ∧
            (∀ z∈closedBall (0:ℂ) 1,(Q z : E3)∈Ω) ∧
            (barrierRegularLocus Q : Set ℂ)=ball (0:ℂ) 1 ∧
            ∃ z : closedDisk,(q z : E3)∈ball c (3*a) := by
  classical
  let X := coordinateToEuclidean ∘ Y
  let K := closure (V : Set M) ∩ X ⁻¹' closedBall c B
  have cont : Continuous X := (tube_surface_isEmbedding emb).continuous
  have compactV : IsCompact (closure (V:Set M)) := by
    let : CompactSpace (closure (V:Set M)) := D.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have compactK : IsCompact K := compactV.inter_right (isClosed_closedBall.preimage cont)
  have sub : K ⊆ (V : Set M) := by
    intro m hm
    by_contra out
    have hfront : m∈frontier (V:Set M) := by
      rw [frontier,V.isOpen.interior_eq]
      exact ⟨hm.1,out⟩
    have a₁ := mem_sphere.mp (edge m hfront)
    have a₂ : dist (coordinateToEuclidean (Y m)) c≤B := hm.2
    linarith
  obtain ⟨T⟩ := tube_disk_homeomorph_plane D interiorV
  obtain ⟨φ,N,dφ,dN,inj,spec,cover⟩ := minimal_disk_regular_closed_subdisk emb.injective reg minim T compactK sub
  have rank z hz := (spec z hz).1
  have surf z hz := (spec z hz).2.2
  have tangent z hz := (spec z hz).2.1
  have inside : MapsTo φ (closedBall 0 1) (ball c R) := by
    intro z hz
    obtain ⟨m,hm,eq,_⟩ := surf z hz
    rw [eq]
    exact insideV hm
  have far : ∀ z∈sphere (0:ℂ) 1,B≤dist (φ z) c := by
    intro z hz
    by_contra hb
    obtain ⟨m,hm,eq,_⟩ := surf z (sphere_subset_closedBall hz)
    have mk : m∈K := ⟨subset_closure hm,by change dist (coordinateToEuclidean (Y m)) c≤B; rw [←eq]; exact (lt_of_not_ge hb).le⟩
    obtain ⟨w,hw,eqw⟩ := cover m mk
    have zw := inj (sphere_subset_closedBall hz) (ball_subset_closedBall hw) (eq.trans eqw.symm)
    exact (not_lt_of_ge (mem_sphere.mp hz).ge) (zw ▸ hw)
  have k₁ : p₁∈K := ⟨subset_closure p₁in,show dist (coordinateToEuclidean (Y p₁)) c≤B from by
    have := mem_ball.mp first; linarith⟩
  obtain ⟨x,hx,eqx⟩ := cover p₁ k₁
  let y := X p₂
  have yc : dist y c<a := second
  have init : dist y (φ x)<2*a := by
    have t := dist_triangle y c (φ x)
    rw [dist_comm c (φ x),eqx] at t
    rw [eqx]
    linarith [mem_ball.mp first]
  obtain ⟨z,hz,nearest,_⟩ := exists_nearest_interior_of_far_boundary dφ.continuous.continuousOn
    yc.le (ball_subset_closedBall hx) (show dist y (φ x)<B-a by linarith) far
  have hz' := ball_subset_closedBall hz
  obtain ⟨m,hm,eqm,hn⟩ := surf z hz'
  have different : y≠φ z := by
    intro e
    have id : p₂=m := (tube_surface_isEmbedding emb).injective (e.trans eqm)
    exact p₂out (id ▸ hm)
  have regularN : ∀ᶠ w in 𝓝 z,dist y (φ z)≤dist y (φ w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact nearest w (ball_subset_closedBall hw)
  have signs := nearest_disk_signed_normal (dφ.differentiable (by simp) z) (rank z hz') hn.1 (tangent z hz') regularN
  obtain ⟨μ⟩ := path m hm
  let μ' : Path y (φ z) := (μ.map cont).cast rfl eqm
  have onSurface : ∀ t, μ' t∈range X := fun t => ⟨μ t,rfl⟩
  have surfN (z' : ℂ) (hz2 : z'∈closedBall (0:ℂ) 1) : ∃ m, φ z'=coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (N z') := by
    obtain ⟨m,_,em,en⟩ := surf z' hz2
    exact ⟨m,em,en⟩
  have choice : ∃ ν : ℂ → E3, ContDiff ℝ ∞ ν ∧
      (∀ w∈closedBall (0:ℂ) 1,∀ v,⟪ν w,fderiv ℝ φ w v⟫=0) ∧
      (∀ w∈closedBall (0:ℂ) 1,∃ m,φ w=coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (ν w)) ∧
      y=φ z+dist y (φ z) • ν z := by
    rcases signs with hp|hn'
    · exact ⟨N,dN,tangent,surfN,hp⟩
    · refine ⟨fun w => -N w,dN.neg,fun w hw v => by rw [inner_neg_left,tangent w hw,neg_zero],?_,hn'⟩
      intro w hw
      obtain ⟨m,em,en⟩ := surfN w hw
      exact ⟨m,em,tube_unit_normal_neg en⟩
  obtain ⟨ν,dν,tν,sν,orient⟩ := choice
  obtain ⟨ℓ,ℓp,ltol,h,γ,embγ,bd,q,Q,morrey,ext,core,harm,inΩ,unbr,u,cross⟩ :=
    immersed_separator_disk_of_nearest_normal emb reg minim (by linarith) tp tr dφ dν inj rank tν sν
      inside far hz different nearest orient μ' onSurface
  refine ⟨ℓ,ℓp,ltol,h,γ,embγ,bd,q,Q,morrey,ext,core,harm,inΩ,unbr,u,?_⟩
  have c₁ : φ z∈ball c (3*a) := by
    have t := dist_triangle (φ z) y c
    rw [dist_comm (φ z) y] at t
    have mn := nearest x (ball_subset_closedBall hx)
    change dist (φ z) c<3*a
    linarith
  have c₂ : y∈ball c (3*a) := by change dist y c<3*a; linarith
  exact (convex_ball c (3*a)).segment_subset c₁ c₂ cross
end
end TwoAxisHelicoid.Paper
