import TwoAxisHelicoid.PaperTwoControlledDiskSheets
import TwoAxisHelicoid.PaperInfiniteSheetPathTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology ContDiff Manifold
theorem many_small_sections_on_compactly_contained_disk {ι:Type*} {l:Filter ι}
    {E:ι→Type*} [∀ i,TopologicalSpace (E i)] [∀ i,T2Space (E i)] (F:∀ i,E i→ℂ) (h:∀ i,E i→ℝ)
    (localF:∀ i,IsLocalHomeomorph (F i)) (ch:∀ i,Continuous (h i))
    (inj:∀ i,Injective (fun p:E i=>(F i p,h i p))) {r:ℝ} (rp:0<r)
    (seeds:UnboundedHeightMultiplicity l (fun i t=>∃p:E i,F i p=0 ∧ h i p=t))
    (near:∀ z∈closedBall (0:ℂ) r,∃ U:Set ℂ,IsOpen U ∧ z∈U ∧ ∀ ε>0,∃ δ:ℝ,0<δ ∧
      ∀ᶠ i in l,∀ p:E i,F i p∈U → |h i p|<δ → ∃ G:ℂ→E i,
      ContinuousOn G U ∧ G (F i p)=p ∧ ∀ z∈U,F i (G z)=z ∧ |h i (G z)|<ε) :
    ∀ε>0,∀k:ℕ,∀ᶠ i in l,∃G:Fin k→ℂ→E i,(∀q,ContinuousOn (G q) (ball 0 r)) ∧
      ∀w∈ball (0:ℂ) r,StrictMono (fun q=>h i (G q w)) ∧ ∀q,F i (G q w)=w ∧ |h i (G q w)|<ε:=by
  let err:=fun (i:ι) (p:E i)=>|h i p|
  obtain ⟨w,wp,uniform⟩:=compact_uniform_sheet_windows F err (isCompact_closedBall _ _) near
  have windows (ε:ℝ) (ep:0<ε):∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ p:E i,F i p∈ball 0 r → err i p<δ →
      ∃ G:ℂ→E i,ContinuousOn G (ball (F i p) w) ∧ G (F i p)=p ∧ ∀ z∈ball (F i p) w,F i (G z)=z ∧ err i (G z)<ε := by
    obtain ⟨δ,dp,ev⟩:=uniform ε ep
    exact ⟨δ,dp,ev.mono (fun _ e p hz=>e p (ball_subset_closedBall hz))⟩
  classical
  intro ε ep k
  obtain ⟨δ,dp,paths⟩:=radial_sheet_paths_of_uniform_windows F err rp wp windows ε ep
  filter_upwards [seeds δ dp k,paths] with i centers path
  obtain ⟨T,count,within⟩:=centers
  let R:=T.orderIsoOfFin count
  have pick(q:Fin k):∃p:E i,F i p=0 ∧ h i p=R q:=(within (R q) (R q).property).2
  choose p fp hp using pick
  let allowed:Set (E i):={v|err i v<ε}
  have sectionAt(q:Fin k):∃G:ℂ→E i,ContinuousOn G (ball 0 r) ∧ G 0=p q ∧ ∀w∈ball (0:ℂ) r,F i (G w)=w ∧ G w∈allowed:=by
    apply controlled_matched_disk_section_of_radial_lifts (localF i) rp (fp q) allowed
    apply path (p q) (fp q)
    change |h i (p q)|<δ
    rw [hp];exact (within _ (R q).property).1
  choose G cont origin data using sectionAt
  refine ⟨G,cont,fun w hw=>⟨?_,fun q=>data q w hw⟩⟩
  intro b c bc
  have seed:h i (p b)<h i (p c):=by rw [hp,hp];exact R.strictMono bc
  have conn:IsPreconnected (ball (0:ℂ) r):=(convex_ball (0:ℂ) r).isPreconnected
  have z0:(0:ℂ)∈ball (0:ℂ) r:=mem_ball_self rp
  have neq(z:ℂ)(hz:z∈ball (0:ℂ) r): h i (G c z)-h i (G b z)≠0:=by
    intro equal
    have meet:G c z=G b z:=inj i (Prod.ext ((data c z hz).1.trans (data b z hz).1.symm) (sub_eq_zero.mp equal))
    have coincide:=(T2Space.isSeparatedMap (F i)).eqOn_of_comp_eqOn (localF i).isLocallyInjective conn (cont c) (cont b)
      (fun y hy=>(data c y hy).1.trans (data b y hy).1.symm) hz meet z0
    rw [origin,origin] at coincide
    exact seed.ne (congrArg (h i) coincide).symm
  have gt:0<h i (G c 0)-h i (G b 0):=by rw [origin,origin];exact sub_pos.mpr seed
  exact sub_pos.mp (conn.lt_of_ne (((ch i).comp_continuousOn (cont c)).sub ((ch i).comp_continuousOn (cont b))) neq ⟨0,z0,gt⟩ hw)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.many_small_sections_on_compactly_contained_disk
