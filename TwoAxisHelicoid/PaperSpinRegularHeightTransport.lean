import TwoAxisHelicoid.PaperSpinSliceLocalDiffeomorphism
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y]

/-- A regular compact set admits a genuine smooth ambient height
translation. On its whole open source the height increments by the exact
second coordinate, which is preserved by the diffeomorphism. -/
theorem spin_compact_regular_height_translation {f : Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {K : Set Y} (ck : IsCompact K) (reg : ∀ y∈K,spinSurfaceRegularAt f y) :
    ∃ (T : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞) (δ:ℝ), 0<δ ∧
      K ×ˢ Ioo (-δ) δ ⊆ T.source ∩ T.target ∧ (∀ y∈K,T (y,0)=(y,0)) ∧
      ∀ p∈T.source,(T p).2=p.2 ∧ f (T p).1=f p.1+p.2 := by
  obtain ⟨F,d,base,sm,der,_,pos⟩ := spin_compact_regular_height_motion sf ck reg
  let h (p:Y × ℝ) := f (F p)-f p.1
  let A (p:Y × ℝ) := (p.1,h p)
  let B (p:Y × ℝ) := (F p,h p)
  have az (y:Y) : A (y,0)=(y,0) := by simp [A,h,base]
  have bz (y:Y) : B (y,0)=(y,0) := by simp [B,h,base]
  let S := K ×ˢ ({0}:Set ℝ)
  have make (W : Y × ℝ→Y × ℝ) (wz : ∀ y,W (y,0)=(y,0))
      (ws : ∀y,∀ᶠ p in 𝓝 (y,(0:ℝ)),ContMDiffAt PI PI ∞ W p)
      (wh : ∀ p,(W p).2=h p) :
      ∃ e : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞, S⊆e.source ∧ (W:Y × ℝ→Y × ℝ)=e := by
    apply spin_compact_local_diffeomorphism_extends W (ck.prod isCompact_singleton)
    · rintro ⟨x,q⟩ ⟨_,rfl : q=0⟩ ⟨y,r⟩ ⟨_,rfl : r=0⟩ eq
      rwa [wz,wz] at eq
    · rintro ⟨⟨y,t⟩,yk,rfl : t=0⟩
      apply spin_height_transverse_slice_local wz (ws y) (d:=d y) _ (ne_of_gt (pos y yk))
      simpa only [wh,h] using (der y).sub_const (f y)
  have sh (y:Y) : ∀ᶠ p in 𝓝 (y,(0:ℝ)),ContMDiffAt PI 𝓘(ℝ) ∞ h p :=
    (sm y).mono (fun p hp=>(sf.contMDiffAt.comp p hp).sub (sf.contMDiffAt.comp p contMDiffAt_fst))
  obtain ⟨a,as,ae⟩ := make A az (fun y=>(sh y).mono (fun _ hp=>contMDiffAt_fst.prodMk hp)) (fun _=>rfl)
  obtain ⟨b,bs,be⟩ := make B bz (fun y=>(sm y).and (sh y) |>.mono (fun _ hp=>hp.1.prodMk hp.2)) (fun _=>rfl)
  let T:=a.symm.trans b
  have old {y:Y} (yk:y∈K) : a (y,0)=(y,0) := (congrFun ae (y,0)).symm.trans (az y)
  have src {y:Y} (yk:y∈K) : (y,(0:ℝ))∈a.source := as ⟨yk,rfl⟩
  have back {y:Y} (yk:y∈K) : a.symm (y,0)=(y,0) := (congrArg a.invFun (old yk).symm).trans (a.left_inv (src yk))
  have ts {y:Y} (yk:y∈K) : (y,(0:ℝ))∈T.source := by
    refine ⟨old yk ▸ a.map_source (src yk),?_⟩
    change a.symm (y,0)∈b.source
    rw [back yk]
    exact bs ⟨yk,rfl⟩
  have zero (y:Y) (yk:y∈K) : T (y,0)=(y,0) := by change b (a.symm (y,0))=(y,0);rw [back yk,←congrFun be,bz y]
  have core : S⊆T.source ∩ T.target := by
    rintro ⟨y,t⟩ ⟨yk,rfl : t=0⟩
    exact ⟨ts yk,zero y yk ▸ T.map_source (ts yk)⟩
  obtain ⟨U,V,_,vo,inc,zV,tube⟩ := generalized_tube_lemma ck isCompact_singleton (T.open_source.inter T.open_target) core
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds (zV (mem_singleton _)))
  refine ⟨T,δ,dp,?_,zero,?_⟩
  · rintro ⟨y,t⟩ ⟨yk,ht⟩
    exact tube ⟨inc yk,inside (by rw [mem_ball,Real.dist_eq,sub_zero];exact abs_lt.mpr ht)⟩
  · intro p hp
    let q:=a.symm p
    have aq : A q=p := (congrFun ae q).trans (a.right_inv hp.1)
    have bq : T p=B q := (congrFun be q).symm
    have qx : q.1=p.1 := by change (A q).1=p.1;exact congrArg Prod.fst aq
    have ht : h q=p.2 := congrArg Prod.snd aq
    rw [bq]
    refine ⟨ht,?_⟩
    change f (F q)=f p.1+p.2
    rw [←qx,←ht]
    simp [h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_compact_regular_height_translation
