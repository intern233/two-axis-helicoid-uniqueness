import TwoAxisHelicoid.PaperBBClosedGaussPatch
import TwoAxisHelicoid.PaperClosedRoundHeightTail
import TwoAxisHelicoid.PaperHeightPoleOfExteriorImage

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- The two escaping physical half-curves in one horizontal level. These
are ordinary continuous curves; no conjugate-height limit is required. -/
structure BBHorizontalLevelArms (M : Type*) [TopologicalSpace M] (W : M→ℂ) (c : ℝ) where
  pos : ℝ→M
  neg : ℝ→M
  cpos : ContinuousOn pos (Ici 0)
  cneg : ContinuousOn neg (Ici 0)
  hpos : ∀ t∈Ici (0:ℝ),(W (pos t)).re=c
  hneg : ∀ t∈Ici (0:ℝ),(W (neg t)).re=c
  sep : Disjoint (pos '' Ici 0) (neg '' Ici 0)
  epos : ∀ K : Set M,IsCompact K → ∃ t∈Ici (0:ℝ),pos t∉K
  eneg : ∀ K : Set M,IsCompact K → ∃ t∈Ici (0:ℝ),neg t∉K

/-- BB §4.3: the two actual closed Gauss half-plane charts, the levelwise
strict containment of ends in their interiors, two escaping arms on each
level, and the connected crossing of high levels give an entire exterior
disk of the height image. -/
theorem bb_exterior_height_of_gauss_geometry {M : Type*} [TopologicalSpace M] [T2Space M]
    {W : M→ℂ} (cw : Continuous W) (inj : Function.Injective W)
    (P Q : BBClosedGaussPatch M W)
    (dis : Disjoint (P.param '' {z : ℂ | 0≤z.re}) (Q.param '' {z : ℂ | 0≤z.re}))
    (tail : ∀ c : ℝ,∃ K : Set M,IsCompact K ∧ ∀ x : M,(W x).re=c → x∉K →
      0<P.separator x ∨ 0<Q.separator x)
    {H : ℝ} (crossing : ∀ c : ℝ, H < |c| → ∃ A : Set M,IsPreconnected A ∧
      (∀ x∈A,(W x).re=c) ∧ (∃ p∈A,0<P.separator p) ∧ (∃ q∈A,0<Q.separator q))
    (limbs : ∀ c : ℝ,Nonempty (BBHorizontalLevelArms M W c))
    {B : ℝ} (op : ∀ p : M, B<‖W p‖ → Set.range W∈𝓝 (W p)) :
    ∀ z : ℂ,2*B<‖z‖ → z∈Set.range W := by
  have excl {x : M} (hp : 0≤P.separator x) (hq : 0≤Q.separator x) : False := by
    have px : x∈P.param '' {z : ℂ | 0≤z.re} := by rw [P.closed_image]; exact hp
    have qx : x∈Q.param '' {z : ℂ | 0≤z.re} := by rw [Q.closed_image]; exact hq
    exact Set.disjoint_left.mp dis px qx
  have ck (c L : ℝ) : IsCompact {x : M | (W x).re=c ∧ |(W x).im|≤L} := by
    apply horizontal_fiber_compact_of_two_gauss_tails cw _ _
    · apply BBClosedGaussPatch.height_proper cw inj P Q dis
      · intro c
        obtain ⟨K,cc,ends⟩ := tail c
        refine ⟨K,cc,?_⟩
        intro x eq hx z
        rcases ends x eq hx with a|b
        · exact a.ne' z
        · exact excl z.ge b.le
      · intro c far
        obtain ⟨A,cc,level,⟨p,hp,pv⟩,⟨q,hq,qv⟩⟩ := crossing c far
        exact ⟨A,cc,level,⟨q,hq,(lt_of_not_ge (fun h=>excl h qv.le)).le⟩,⟨p,hp,pv.le⟩⟩
    · apply BBClosedGaussPatch.height_proper cw inj Q P dis.symm
      · intro c
        obtain ⟨K,cc,ends⟩ := tail c
        refine ⟨K,cc,?_⟩
        intro x eq hx z
        rcases ends x eq hx with a|b
        · exact excl a.le z.ge
        · exact b.ne' z
      · intro c far
        obtain ⟨A,cc,level,⟨p,hp,pv⟩,⟨q,hq,qv⟩⟩ := crossing c far
        exact ⟨A,cc,level,⟨p,hp,(lt_of_not_ge (fun h=>excl pv.le h)).le⟩,⟨q,hq,qv.le⟩⟩
    · intro c
      obtain ⟨K,cc,ends⟩ := tail c
      refine ⟨K,cc,?_⟩
      intro x eq hx
      rw [P.closed_image,Q.closed_image]
      exact (ends x eq hx).imp le_of_lt le_of_lt
    · exact continuousOn_iff_continuous_domRestrict.mpr P.closed_param.continuous
    · exact continuousOn_iff_continuous_domRestrict.mpr Q.closed_param.continuous
  apply height_image_contains_exterior_of_levelwise_compact cw op ck
  intro c L
  obtain ⟨a⟩ := limbs c
  exact escaping_horizontal_arms_give_both_directions cw inj (ck c) a.cpos a.cneg a.hpos a.hneg
    a.sep a.epos a.eneg L

/-- On an a priori finite-modulus round annulus this gives its puncture
and the true pole orders, without exterior-surjectivity or inverse
regularity assumptions. -/
theorem bb_round_height_poles_of_gauss_geometry {r ρ R H : ℝ} (hr : 0≤r) (lt : r<ρ) (small : ρ<R)
    {W : ℂ→ℂ} (an : AnalyticOnNhd ℂ W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (inj : InjOn W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (P Q : BBClosedGaussPatch (BBClosedRoundTail r ρ) (fun z=>W z.val))
    (dis : Disjoint (P.param '' {z : ℂ | 0≤z.re}) (Q.param '' {z : ℂ | 0≤z.re}))
    (tail : ∀ c : ℝ,∃ K : Set (BBClosedRoundTail r ρ),IsCompact K ∧
      ∀ x : BBClosedRoundTail r ρ,(W x.val).re=c → x∉K → 0<P.separator x ∨ 0<Q.separator x)
    (crossing : ∀ c : ℝ, H < |c| → ∃ A : Set (BBClosedRoundTail r ρ),IsPreconnected A ∧
      (∀ x∈A,(W x.val).re=c) ∧ (∃ p∈A,0<P.separator p) ∧ (∃ q∈A,0<Q.separator q))
    (limbs : ∀ c : ℝ,Nonempty (BBHorizontalLevelArms (BBClosedRoundTail r ρ) (fun z=>W z.val) c)) :
    r=0 ∧ MeromorphicAt W 0 ∧ meromorphicOrderAt W 0=((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv W) 0 ∧ meromorphicOrderAt (deriv W) 0=((-2:ℤ):WithTop ℤ) := by
  obtain ⟨B,op⟩ := closed_round_tail_height_open_at_large_values lt small an inj
  have within (p : BBClosedRoundTail r ρ) : p.val∈{z : ℂ | r<‖z‖ ∧ ‖z‖<R} :=
    ⟨p.property.1,p.property.2.trans_lt small⟩
  have cw : Continuous (fun z : BBClosedRoundTail r ρ => W z.val) :=
    continuous_iff_continuousAt.mpr (fun x=>(an x.val (within x)).continuousAt.comp continuous_subtype_val.continuousAt)
  have inject : Function.Injective (fun z : BBClosedRoundTail r ρ => W z.val) :=
    fun x y h=>Subtype.ext (inj (within x) (within y) h)
  have ext := bb_exterior_height_of_gauss_geometry cw inject P Q dis tail crossing limbs op
  apply height_double_pole_of_univalent_exterior_image hr an inj (L:=2*B)
  intro u hu
  obtain ⟨p,eq⟩ := ext u hu
  exact ⟨p.val,within p,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bb_exterior_height_of_gauss_geometry
#print axioms TwoAxisHelicoid.Paper.bb_round_height_poles_of_gauss_geometry
