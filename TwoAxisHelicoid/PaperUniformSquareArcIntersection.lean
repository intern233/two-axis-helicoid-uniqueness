import TwoAxisHelicoid.PaperContinuousSquareArcContact
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology unitInterval

/-- Strict separation of the values of two continuous functions on
compact parameter spaces persists under compact-open convergence. -/
theorem eventually_strictly_separated_compact_maps {ι A B:Type*}
    [TopologicalSpace A] [CompactSpace A] [Nonempty A] [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {l:Filter ι} {a:ι→C(A,ℝ)} {b:ι→C(B,ℝ)} {f:C(A,ℝ)} {g:C(B,ℝ)}
    (ca:Tendsto a l (𝓝 f)) (cb:Tendsto b l (𝓝 g)) (strict:∀ x y,f x<g y) :
    ∀ᶠ j in l,∀ x y,a j x<b j y:=by
  obtain ⟨x,_,top⟩:=isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
  obtain ⟨y,_,bot⟩:=isCompact_univ.exists_isMinOn univ_nonempty g.continuous.continuousOn
  let t:=(f x+g y)/2
  have mid:f x<t ∧ t<g y:=by dsimp [t];constructor <;> linarith only [strict x y]
  have lo:∀ᶠ j in l,MapsTo (a j) univ (Iio t):=ca
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Iio).mem_nhds
      (fun z _=>(top (mem_univ z)).trans_lt mid.1))
  have hi:∀ᶠ j in l,MapsTo (b j) univ (Ioi t):=cb
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi).mem_nhds
      (fun z _=>mid.2.trans_le (bot (mem_univ z))))
  filter_upwards [lo,hi] with j jl jh x y
  exact (jl (mem_univ x)).trans (jh (mem_univ y))

/-- A disk and arc with strict Cartesian signs on all six faces continue
to intersect for every sufficiently close pair, for an arbitrary common
filter of indices. Only uniform convergence and continuity enter. -/
theorem uniformly_approximated_square_arc_intersect {ι E:Type*} [UniformSpace E] {l:Filter ι}
    (T:E→Fin 3→ℝ) (ct:Continuous T) (inj:Injective T)
    {D: C(unitInterval×unitInterval,E)} {γ:C(unitInterval,E)}
    (D' : ι→C(unitInterval×unitInterval,E)) (γ' : ι→C(unitInterval,E))
    (ud:TendstoUniformly (fun j p=>D' j p) D l) (ug:TendstoUniformly (fun j t=>γ' j t) γ l)
    (left:∀ s t,T (D (0,s)) 0<T (γ t) 0) (right:∀ s t,T (γ t) 0<T (D (1,s)) 0)
    (front:∀ s t,T (D (s,0)) 1<T (γ t) 1) (back:∀ s t,T (γ t) 1<T (D (s,1)) 1)
    (below:∀ p,T (γ 0) 2<T (D p) 2) (above:∀ p,T (D p) 2<T (γ 1) 2) :
    ∀ᶠ j in l,∃ p t,D' j p=γ' j t:=by
  let T' (i:Fin 3):C(E,ℝ):=⟨fun y=>T y i,(continuous_apply i).comp ct⟩
  have dc:=ContinuousMap.tendsto_iff_tendstoUniformly.mpr ud
  have gc:=ContinuousMap.tendsto_iff_tendstoUniformly.mpr ug
  have ds {A:Type} [TopologicalSpace A] (i:Fin 3) (u:C(A,unitInterval×unitInterval)) :
      Tendsto (fun j=>(T' i).comp ((D' j).comp u)) l (𝓝 ((T' i).comp (D.comp u))):=
    ((ContinuousMap.continuous_postcomp (T' i)).comp (ContinuousMap.continuous_precomp u)).continuousAt.tendsto.comp dc
  have gs {A:Type} [TopologicalSpace A] (i:Fin 3) (v:C(A,unitInterval)) :
      Tendsto (fun j=>(T' i).comp ((γ' j).comp v)) l (𝓝 ((T' i).comp (γ.comp v))):=
    ((ContinuousMap.continuous_postcomp (T' i)).comp (ContinuousMap.continuous_precomp v)).continuousAt.tendsto.comp gc
  let e (t:unitInterval):C(unitInterval,unitInterval×unitInterval):=⟨fun s=>(t,s),continuous_const.prodMk continuous_id⟩
  let h (t:unitInterval):C(unitInterval,unitInterval×unitInterval):=⟨fun s=>(s,t),continuous_id.prodMk continuous_const⟩
  let zero:C(unitInterval,unitInterval):=ContinuousMap.const _ 0
  let one:C(unitInterval,unitInterval):=ContinuousMap.const _ 1
  have lft:=eventually_strictly_separated_compact_maps (ds 0 (e 0)) (gs 0 (.id _)) left
  have rgt:=eventually_strictly_separated_compact_maps (gs 0 (.id _)) (ds 0 (e 1)) (fun t s=>right s t)
  have fnt:=eventually_strictly_separated_compact_maps (ds 1 (h 0)) (gs 1 (.id _)) front
  have bck:=eventually_strictly_separated_compact_maps (gs 1 (.id _)) (ds 1 (h 1)) (fun t s=>back s t)
  have low:=eventually_strictly_separated_compact_maps (gs 2 zero) (ds 2 (.id _)) (fun _ p=>below p)
  have high:=eventually_strictly_separated_compact_maps (ds 2 (.id _)) (gs 2 one) (fun p _=>above p)
  filter_upwards [lft,rgt,fnt,bck,low,high] with j le ri fr ba lo hi
  exact continuous_square_arc_intersection T ct inj (D' j) (γ' j) (D' j).continuous (γ' j).continuous
    le (fun s t=>ri t s) fr (fun s t=>ba t s) (lo 0) (fun p=>hi p 1)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_approximated_square_arc_intersect
