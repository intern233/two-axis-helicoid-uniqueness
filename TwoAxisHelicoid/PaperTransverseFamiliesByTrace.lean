import TwoAxisHelicoid.PaperTransverseOrdinaryImageGerm
import TwoAxisHelicoid.PaperCompactSurgeryUnchangedTrace
import TwoAxisHelicoid.PaperRebasedRegularSpinCurve

/-! Ordinary transverse intersections of compact families of smooth circles are
detected by the local set of image points, independently of all parameter labels. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {I J Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

abbrev SpinFamilyDomain (I : Type) := Σ _i : I, OrientationCircle

def spinFamilyMap (u : I→RegularSpinCurve Y) : C(SpinFamilyDomain I,Y) :=
  ⟨fun x=>(u x.1).map x.2,continuous_sigma_iff.mpr (fun i=>(u i).map.continuous)⟩

def spinFamilyParam (i : I) (t : ℝ) : SpinFamilyDomain I := ⟨i,(t:OrientationCircle)⟩

def spinFamilyTransverse (u : I→RegularSpinCurve Y) : Prop :=
  ∀ i j (s t : ℝ),spinFamilyParam i s ≠ spinFamilyParam j t →
    (u i).map (s:OrientationCircle)=(u j).map (t:OrientationCircle) →
    let c := chartAt ℂ ((u i).map (s:OrientationCircle))
    crossingDeterminant (deriv (c ∘ circleRealParameter (u i).map) s)
      (deriv (c ∘ circleRealParameter (u j).map) t)≠0


private theorem spinParam_hasDerivAt (u : RegularSpinCurve Y) (s : ℝ) (p : Y)
    (e : u.map (s:OrientationCircle)=p) :
    HasDerivAt (chartAt ℂ p ∘ circleRealParameter u.map) (deriv (chartAt ℂ p ∘ circleRealParameter u.map) s) s := by
  subst p
  have ds := (contMDiffAt_iff_target.mp (u.smooth s)).2.contDiffAt
  exact (ds.differentiableAt (by simp)).hasDerivAt

theorem spinFamilyTransverse_of_ordinary_trace [T2Space Y] [Finite J]
    (u : I→RegularSpinCurve Y) (w : J→RegularSpinCurve Y)
    (old : spinFamilyTransverse u)
    (subset : spinCurveMultipleImage (spinFamilyMap w) ⊆ spinCurveMultipleImage (spinFamilyMap u))
    (ordinary : ∀ a b d,spinNoTripleAt (spinFamilyMap w) a b d)
    (trace : ∀ q∈spinCurveMultipleImage (spinFamilyMap w),∀ᶠ z in 𝓝 q,
      z∈range (spinFamilyMap u) → z∈range (spinFamilyMap w)) : spinFamilyTransverse w := by
  intro i j s t neq same
  let p := (w i).map (s:OrientationCircle)
  let c := chartAt ℂ p
  let A := spinFamilyMap w
  let B := spinFamilyMap u
  let l := spinFamilyParam i
  let k := spinFamilyParam j
  have get₁ : A (l s)=p := rfl
  have get₂ : A (k t)=p := same.symm
  have mult : p∈spinCurveMultipleImage A := ⟨l s,k t,neq,get₁,get₂⟩
  obtain ⟨⟨i₀,a⟩,⟨j₀,b⟩,diff,xp,yp⟩ := subset mult
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective b
  let f := circleRealParameter (u i₀).map
  let g := circleRealParameter (u j₀).map
  have fa : f a=p := xp
  have gb : g b=p := yp
  have op (j : J) : IsOpenMap (spinFamilyParam j) :=
    isOpenMap_sigmaMk.comp (QuotientAddGroup.isOpenMap_coe : IsOpenMap (fun s : ℝ=>(s:OrientationCircle)))
  have fibre (q : SpinFamilyDomain J) (h : A q=p) : q=l s ∨ q=k t := by
    by_cases h₁ : q=l s
    · exact Or.inl h₁
    by_cases h₂ : q=k t
    · exact Or.inr h₂
    exact (ordinary _ _ q neq (Ne.symm h₁) (Ne.symm h₂) (get₁.trans get₂.symm) (get₁.trans h.symm)).elim
  have traces (k : I) (t : ℝ) (e : circleRealParameter (u k).map t=p) :
      ∀ᶠ x in 𝓝 t,circleRealParameter (u k).map x∈range A := by
    have tend : Tendsto (circleRealParameter (u k).map) (𝓝 t) (𝓝 p) := by
      rw [←e]
      exact (circleRealParameter (u k).map).continuous.continuousAt
    filter_upwards [tend.eventually (trace p mult)] with r h
    exact h ⟨spinFamilyParam k r,rfl⟩
  have oldD : crossingDeterminant (deriv (c ∘ f) a) (deriv (c ∘ g) b)≠0 := by
    change crossingDeterminant (deriv (chartAt ℂ p ∘ f) a) (deriv (chartAt ℂ p ∘ g) b)≠0
    rw [←fa]
    exact old i₀ j₀ a b diff (fa.trans gb.symm)
  have newV : deriv (c ∘ circleRealParameter (w i).map) s≠0 := (w i).regular s
  have newW : deriv (c ∘ circleRealParameter (w j).map) t≠0 := by
    change deriv (chartAt ℂ p ∘ circleRealParameter (w j).map) t≠0
    rw [←show (w j).map (t:OrientationCircle)=p from same.symm]
    exact (w j).regular t
  exact crossing_determinant_of_compact_ordinary_trace A p c l k s t (op _) (op _) get₁ get₂ fibre
    (spinParam_hasDerivAt (w i) s p rfl) (spinParam_hasDerivAt (w j) t p same.symm) newV newW
    f g a b fa gb f.continuous.continuousAt g.continuous.continuousAt (traces i₀ a fa) (traces j₀ b gb)
    (spinParam_hasDerivAt (u i₀) a p fa) (spinParam_hasDerivAt (u j₀) b p gb) oldD

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFamilyTransverse_of_ordinary_trace
