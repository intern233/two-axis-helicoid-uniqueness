import TwoAxisHelicoid.PaperSmoothNormalGermNeighborhood
import TwoAxisHelicoid.PaperFlexibleEmbeddedCurveCollars

/-! Every smooth embedded circle has an arbitrarily localized collar whose
entire compact normal band is smooth and regular in both variables. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem uniform_spin_thick_smooth_band {F : SpinThickMap Y} (near : spinThickSmoothNeighborhood F) :
    ∃ ε>0,∀ z : ℂ,|z.im|<ε → ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinThickParameter F) z := by
  let B := spinThickParameter F
  let R := interior {z | ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ B z}
  have op : IsOpen (spinThickQuotient '' R) := spinThickQuotient_local.isOpenMap _ isOpen_interior
  have core : univ ×ˢ ({0}:Set ℝ) ⊆ spinThickQuotient '' R := by
    rintro ⟨q,r⟩ ⟨_,hr⟩
    obtain rfl : r=0 := hr
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨(t:ℂ),mem_interior_iff_mem_nhds.mpr (near t),by simp [spinThickQuotient]⟩
  obtain ⟨A,J,_,oj,all,inside,safe⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op core
  obtain ⟨ε,ep,inc⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds (inside (mem_singleton _)))
  refine ⟨ε,ep,fun z hz=>?_⟩
  have m : spinThickQuotient z∈spinThickQuotient '' R := safe ⟨all (mem_univ _),inc (by simpa [Real.dist_eq,spinThickQuotient] using hz)⟩
  obtain ⟨w,hw,eq⟩ := m
  let D := w-z
  have shift (s : ℂ) : B (s+D)=B s := by
    apply congrArg F
    change (((s+D).re:OrientationCircle),(s+D).im)=((s.re:OrientationCircle),s.im)
    apply Prod.ext
    · have e := congrArg Prod.fst eq
      change (w.re:OrientationCircle)=(z.re:OrientationCircle) at e
      simp [D,e]
    · have e := congrArg Prod.snd eq
      change w.im=z.im at e
      simp [D,e]
  have ez : z+D=w := by dsimp [D];abel
  have sw : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ B w := interior_subset hw
  have sz : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (B ∘ (fun s : ℂ=>s+D)) z :=
    (ez ▸ sw).comp z (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  exact sz.congr_of_eventuallyEq (Eventually.of_forall (fun x=>(shift x).symm))

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem SpinAnnularCollar.rescale_of_le_one {v : C(OrientationCircle,Y)} (K : SpinAnnularCollar v)
    {s : ℝ} (sp : 0<s) (s1 : s≤1) :
    ∃ L : SpinAnnularCollar v,(∀ p,L.chart p=K.chart (p.1,s*p.2)) ∧ L.closedBand ⊆ K.closedBand := by
  let H := (Homeomorph.refl OrientationCircle).prodCongr (Homeomorph.mulLeft₀ s sp.ne')
  let g := H.toOpenPartialHomeomorph.trans K.chart
  have safe (r : ℝ) (m : r∈Icc (-1:ℝ) 1) : s*r∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul,abs_of_pos sp]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr m) sp.le).trans (by simpa using s1)
  let L : SpinAnnularCollar v := ⟨g,fun ⟨q,r⟩ m=>⟨mem_univ _,K.source ⟨mem_univ _,safe r m.2⟩⟩,fun q=>by
    change K.chart (q,s*0)=_
    rw [mul_zero,K.center]⟩
  exact ⟨L,fun _=>rfl,fun _ ⟨⟨q,r⟩,m,e⟩=>⟨(q,s*r),⟨mem_univ _,safe r m.2⟩,e⟩⟩

def SpinFullNormalCollar (u : SpinEmbeddedCircle Y) (K : SpinAnnularCollar u.curve.map) : Prop :=
  ∃ (F : SpinThickMap Y) (a : OrientationCircle→ℝ) (δ : ℝ),SpinNormalThickening u.curve F a ∧
    (∀ q,0<a q) ∧ 0<δ ∧ (∀ p,K.chart p=F (p.1,δ*p.2)) ∧ ∀ z : ℂ,|z.im|≤δ →
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinThickParameter F) z ∧ spinCoordinateRegular (spinThickParameter F) z

variable [T2Space Y]
theorem embedded_curve_has_full_normal_collar (u : SpinEmbeddedCircle Y) (W : Set Y)
    (ow : IsOpen W) (uw : range u.curve.map ⊆ W) :
    ∃ L : SpinAnnularCollar u.curve.map,L.closedBand ⊆ W ∧ SpinFullNormalCollar u L := by
  obtain ⟨F,a,h,near,pos⟩ := smooth_regular_circle_has_positive_normal_neighborhood u.curve u.smooth
  obtain ⟨K,δ,dp,eq⟩ := embedded_circle_collar_of_local_thickening u.curve.map u.injective F h.center
    (spinNormalThickening_locally_invertible h pos)
  obtain ⟨K',d,dd,scaled,inside⟩ := K.shrink_into_open W ow uw
  obtain ⟨ε,ep,smooth⟩ := uniform_spin_thick_smooth_band near
  obtain ⟨η,hp,reg⟩ := normal_thickening_regular_band u.curve h pos
  let b := δ*d
  have bp : 0<b := mul_pos dp dd
  let s := min 1 (min ε η/(2*b))
  have sp : 0<s := lt_min one_pos (div_pos (lt_min ep hp) (by positivity))
  obtain ⟨L,eqL,sub⟩ := K'.rescale_of_le_one sp (min_le_left ..)
  have bound : b*s<min ε η := by
    have v : s≤min ε η/(2*b) := min_le_right .. 
    have e := (le_div_iff₀ (by positivity : 0<2*b)).mp v
    nlinarith [mul_pos bp sp]
  refine ⟨L,sub.trans inside,F,a,b*s,h,pos,mul_pos bp sp,fun p=>?_,fun z hz=>
    ⟨smooth z (lt_of_le_of_lt hz (bound.trans_le (min_le_left ..))),reg z (lt_of_le_of_lt hz (bound.trans_le (min_le_right ..)))⟩⟩
  rw [eqL,scaled,eq]
  simp only [b,mul_assoc]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_curve_has_full_normal_collar
