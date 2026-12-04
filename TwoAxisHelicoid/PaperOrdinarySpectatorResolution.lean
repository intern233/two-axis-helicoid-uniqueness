import TwoAxisHelicoid.PaperSmoothingSpectatorParameters
import TwoAxisHelicoid.PaperChargedTripleObstruction

/-! An arbitrarily large compact family can be present outside the chosen pair of
parameter intervals. Every retained multiple value has its old fiber; no triple is created. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped Topology ContDiff Manifold

theorem SpinFiberParam.noTriple {X X' Y : Type} {A : X→Y} {A' : X'→Y}
    (equiv : SpinFiberParam A A') (old : ∀ a b c,spinNoTripleAt A' a b c) :
    ∀ a b c, spinNoTripleAt A a b c := by
  obtain ⟨e,eq⟩ := equiv
  intro a b c ab ac bc va vb
  exact old (e a) (e b) (e c) (fun h=>ab (e.injective h)) (fun h=>ac (e.injective h))
    (fun h=>bc (e.injective h)) ((eq a).symm.trans (va.trans (eq b))) ((eq a).symm.trans (vb.trans (eq c)))

private theorem noTriple_of_exterior {X Y : Type} (A : X→Y) (B : Set X) (f g : ℝ→Y)
    (old : ∀ a b c, spinNoTripleAt A a b c)
    (separated : ∀ t∈Ioo (-1:ℝ) 2,f t∉spinCurveMultipleImage (spinResolvedMap A B f g) ∧
      g t∉spinCurveMultipleImage (spinResolvedMap A B f g)) :
    ∀ a b c, spinNoTripleAt (spinResolvedMap A B f g) a b c := by
  let F := spinResolvedMap A B f g
  let K := Ioo (-1:ℝ) 2
  have exterior (t : B ⊕ (K ⊕ K)) (hit : F t∈spinCurveMultipleImage F) : ∃ x : B,t=Sum.inl x := by
    rcases t with x|(s|s)
    · exact ⟨x,rfl⟩
    · exact ((separated s.val s.property).1 hit).elim
    · exact ((separated s.val s.property).2 hit).elim
  intro a b c ab ac bc va vb
  change F a=F b at va
  change F a=F c at vb
  have hit : F a∈spinCurveMultipleImage F := ⟨a,b,ab,rfl,va.symm⟩
  obtain ⟨a',rfl⟩ := exterior a hit
  obtain ⟨b',rfl⟩ := exterior b (va ▸ hit)
  obtain ⟨c',rfl⟩ := exterior c (vb ▸ hit)
  exact old a'.val b'.val c'.val (fun h=>ab (congrArg Sum.inl (Subtype.ext h)))
    (fun h=>ac (congrArg Sum.inl (Subtype.ext h))) (fun h=>bc (congrArg Sum.inl (Subtype.ext h))) va vb

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
def SurfaceCrossingResolution.enlarge {u v : ℝ → Y} {U W : Set Y} (R : SurfaceCrossingResolution u v U) (inc : U⊆W) :
    SurfaceCrossingResolution u v W where
  scale := R.scale
  scale_pos := R.scale_pos
  first := R.first
  second := R.second
  first_left := R.first_left
  first_right := R.first_right
  second_left := R.second_left
  second_right := R.second_right
  first_smooth := R.first_smooth
  second_smooth := R.second_smooth
  first_in t ht := inc (R.first_in t ht)
  second_in t ht := inc (R.second_in t ht)
  first_chart := R.first_chart
  second_chart := R.second_chart
  first_velocity := R.first_velocity
  second_velocity := R.second_velocity
  first_injective := R.first_injective
  second_injective := R.second_injective
  disjoint := R.disjoint

theorem compact_spectator_resolution_with_ordinary_fibers
    {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
    (A : C(X,Y)) (D : C(Z,Y)) (i j : ℝ→X)
    (opArcs : ∀ ε>0,IsOpen (i '' Ioo (-ε) ε ∪ j '' Ioo (-ε) ε))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ i)) (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ j))
    (cross : A (i 0)=A (j 0)) (ne : i 0≠j 0)
    (fiber : ∀ x, A x=A (i 0) → x=i 0 ∨ x=j 0) (away : ∀ z,D z≠A (i 0))
    (fin : (spinCurveMultipleImage (spinSumMap D A)).Finite)
    (ordinary : ∀ x y z, spinNoTripleAt (spinSumMap D A) x y z)
    (W : TopologicalSpace.Opens Y) (cw : A (i 0)∈W) (bound : ℝ) (hp : 0<bound)
    (tr : crossingDeterminant (deriv (chartAt ℂ (A (i 0)) ∘ (A ∘ i)) 0)
      (deriv (chartAt ℂ (A (i 0)) ∘ (A ∘ j)) 0)≠0) :
    ∃ (N : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution (A ∘ i) (A ∘ j) N),
      let B := spinCutExterior (fun t=>Sum.inr (i t) : ℝ → Z ⊕ X) (fun t=>Sum.inr (j t)) R.scale
      let F := spinResolvedMap (spinSumMap D A) B R.first R.second
      A (i 0)∈N ∧ N≤W ∧ R.scale<bound ∧
      spinCurveMultipleImage F=spinCurveMultipleImage (spinSumMap D A) \ {A (i 0)} ∧
      (spinCurveMultipleImage F).ncard+1=(spinCurveMultipleImage (spinSumMap D A)).ncard ∧
      (∀ q∈N,q∉spinCurveMultipleImage F) ∧ ∀ x y z,spinNoTripleAt F x y z := by
  let T := spinSumMap D A
  let p := A (i 0)
  let M := spinCurveMultipleImage T
  let N : TopologicalSpace.Opens Y := ⟨(W:Set Y)∩(M \ {p})ᶜ,W.isOpen.inter (fin.sdiff (t:={p})).isClosed.isOpen_compl⟩
  have nz : p∈N := ⟨cw,fun h=>h.2 rfl⟩
  let l : ℝ → Z ⊕ X := fun t=>Sum.inr (i t)
  let k : ℝ → Z ⊕ X := fun t=>Sum.inr (j t)
  have openArc (ε : ℝ) (pos : 0<ε) : IsOpen (l '' Ioo (-ε) ε ∪ k '' Ioo (-ε) ε) := by
    have im := (isOpenMap_inr (X:=Z) (Y:=X)) _ (opArcs ε pos)
    simpa only [Set.image_union,Set.image_image] using im
  have fb (q : Z ⊕ X) (eq : T q=T (l 0)) : q=l 0 ∨ q=k 0 := by
    rcases q with z|x
    · exact (away z eq).elim
    · exact (fiber x eq).imp (congrArg Sum.inr) (congrArg Sum.inr)
  obtain ⟨R,sz,sets,cards⟩ := compact_crossing_resolution_erases_multiple_point T l k openArc hu hv cross
    (fun eq=>ne (Sum.inr.inj eq)) fb fin N nz bound hp tr
  let B := spinCutExterior l k R.scale
  let F := spinResolvedMap T B R.first R.second
  have noN (q : Y) (h : q∈N) : q∉spinCurveMultipleImage F := by rw [sets];exact h.2
  refine ⟨N,R,nz,fun _ h=>h.1,sz,sets,cards,noN,?_⟩
  apply noTriple_of_exterior T B R.first R.second ordinary
  intro t ht
  exact ⟨noN _ (R.first_in t (Ioo_subset_Icc_self ht)),noN _ (R.second_in t (Ioo_subset_Icc_self ht))⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_spectator_resolution_with_ordinary_fibers
