import TwoAxisHelicoid.PaperSmoothNormalGermNeighborhood
import TwoAxisHelicoid.PaperSmoothNullCurveLevelCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable [T2Space Y]
theorem smooth_circle_has_collar_on_neighborhood (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (iu : Function.Injective u.map) :
    ∃ (K : SpinAnnularCollar u.map) (F : SpinThickMap Y) (a : OrientationCircle→ℝ) (δ : ℝ),
      SpinNormalThickening u F a ∧ spinThickSmoothNeighborhood F ∧ (∀ q,0<a q) ∧ 0<δ ∧ ∀ p,K.chart p=F (p.1,δ*p.2) := by
  obtain ⟨F,a,h,strong,pos⟩ := smooth_regular_circle_has_positive_normal_neighborhood u su
  obtain ⟨K,δ,dd,eq⟩ := embedded_circle_collar_of_local_thickening u.map iu F h.center (spinNormalThickening_locally_invertible h pos)
  exact ⟨K,F,a,δ,h,strong,pos,dd,eq⟩

def SpinOpenSmoothPositiveCollar (u : SpinEmbeddedCircle Y) (K : SpinAnnularCollar u.curve.map) : Prop :=
  ∃ (F : SpinThickMap Y) (a : OrientationCircle→ℝ) (δ : ℝ),SpinNormalThickening u.curve F a ∧ spinThickSmoothNeighborhood F ∧
    (∀ q,0<a q) ∧ 0<δ ∧ ∀ p,K.chart p=F (p.1,δ*p.2)

theorem embedded_multicurve_has_disjoint_open_smooth_collars (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Finite J] (u : J→SpinEmbeddedCircle Y) (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map))) :
    ∃ K : (i : J)→SpinAnnularCollar (u i).curve.map,Pairwise (fun i j=>Disjoint (K i).closedBand (K j).closedBand) ∧
      (∀ i,spinCutCharacter (K i).cut=(u i).dual) ∧ ∀ i,SpinOpenSmoothPositiveCollar (u i) (K i) := by
  obtain ⟨W,op,inside,sep⟩ := finite_disjoint_compacts_have_disjoint_opens _ (fun i=>isCompact_range (u i).curve.map.continuous) apart
  have one (i : J) : ∃ L : SpinAnnularCollar (u i).curve.map,L.closedBand⊆W i ∧ SpinOpenSmoothPositiveCollar (u i) L := by
    obtain ⟨K,F,a,δ,h,strong,pos,dp,eq⟩ := smooth_circle_has_collar_on_neighborhood (u i).curve (u i).smooth (u i).injective
    obtain ⟨L,d,dl,scaled,band⟩ := K.shrink_into_open (W i) (op i) (inside i)
    refine ⟨L,band,F,a,δ*d,h,strong,pos,mul_pos dp dl,fun p=>?_⟩
    rw [scaled,eq]
    simp only [mul_assoc]
  choose K inc positive using one
  refine ⟨K,fun i j d=>(sep d).mono (inc i) (inc j),fun i=>?_,positive⟩
  obtain ⟨F,a,δ,h,_,pos,dp,eq⟩ := positive i
  exact spinNormalCollar_character gen (u i) (K i) F h pos dp eq


end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_multicurve_has_disjoint_open_smooth_collars
