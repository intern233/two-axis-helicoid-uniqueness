import TwoAxisHelicoid.PaperPathOnPrescribedSubdivision
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Set.Finite.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped unitInterval Topology

/-- A loop in a multiplicity-one limit is uniformly tracked by genuinely
closed continuous curves on the original members. Only local hits and
arbitrarily short connections between actual nearby samples are needed. -/
theorem uniformly_track_closed_loop_from_short_original_paths
    {J P X:Type*} [TopologicalSpace P] [Nonempty P] [PseudoMetricSpace X]
    {l:Filter J} (F:J→P→X) (γ:C(unitInterval,X)) (closed:γ 0=γ 1)
    (hits:∀ s:unitInterval,∀ r:ℝ,0<r → ∀ᶠ j in l,∃ p,dist (F j p) (γ s)<r)
    (localPaths:∀ s:unitInterval,∀ e:ℝ,0<e → ∃ r:ℝ,0<r ∧ r≤e ∧ ∀ᶠ j in l,
      ∀ p q,dist (F j p) (γ s)<r → dist (F j q) (γ s)<r →
        JoinedIn ((F j) ⁻¹' ball (γ s) e) p q)
    (ε:ℝ) (ep:0<ε) :
    ∀ᶠ j in l,∃ α:C(unitInterval,P),α 0=α 1 ∧ ∀ s,dist (F j (α s)) (γ s)<ε := by
  classical
  choose r pos short joined using (fun s=>localPaths s (ε/2) (half_pos ep))
  let V:=fun s=>γ ⁻¹' ball (γ s) (r s/2)
  obtain ⟨t,t0,mon,⟨n,last⟩,sub⟩:=exists_monotone_Icc_subset_open_cover_unitInterval
    (c:=V) (fun _=>γ.continuous.isOpen_preimage _ isOpen_ball)
    (fun s _=>mem_iUnion.mpr ⟨s,mem_ball_self (half_pos (pos s))⟩)
  choose center contains using sub
  let indices:=Finset.range (n+1)
  have nz:indices.Nonempty:=⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k,_,least⟩:=indices.exists_min_image (fun i=>r (center i)) nz
  let δ:=r (center k)/2
  have δp:0<δ:=half_pos (pos _)
  have bound (i:ℕ) (hi:i<n+1):δ≤r (center i)/2:=by
    have h:=least i (Finset.mem_range.mpr hi)
    exact div_le_div_of_nonneg_right h (by norm_num)
  let pts:Finset X:=(Finset.range (n+2)).image (fun i=>γ (t i))
  have touch (v:X) (hv:v∈pts):∀ᶠ j in l,∃ p,dist (F j p) v<δ:=by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    exact hits _ _ δp
  filter_upwards [(eventually_all_finset pts).mpr touch,
    (eventually_all_finset indices).mpr (fun i _=>joined (center i))] with j sample arcs
  let lift (v:X):P:=if h:v∈pts then (sample v h).choose else Classical.choice inferInstance
  have atVertex (i:ℕ) (hi:i<n+2):dist (F j (lift (γ (t i)))) (γ (t i))<δ:=by
    have h:γ (t i)∈pts:=Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
    simpa [lift,h] using (sample _ h).choose_spec
  let p:=fun s=>lift (γ s)
  have along (i:ℕ) (hi:i<n+1) (m:ℕ) (hm:m<n+2) (cell:t m∈Icc (t i) (t (i+1))):
      dist (F j (p (t m))) (γ (center i))<r (center i):=by
    have h:dist (γ (t m)) (γ (center i))<r (center i)/2:=mem_ball.mp (contains i cell)
    have h':=atVertex m hm
    exact (dist_triangle _ (γ (t m)) _).trans_lt (by linarith only [h,h',bound i hi])
  have edge (i:ℕ) (hi:i<n+1):JoinedIn ((F j) ⁻¹' ball (γ (center i)) (ε/2)) (p (t i)) (p (t (i+1))):=by
    have ord:=mon (Nat.le_succ i)
    exact arcs i (Finset.mem_range.mpr hi) _ _ (along i hi i (by omega) ⟨le_rfl,ord⟩)
      (along i hi (i+1) (by omega) ⟨ord,le_rfl⟩)
  obtain ⟨α,start,tail,cells⟩:=paths_glued_on_monotone_subdivision t mon p (n+1) (fun i hi=>(edge i hi).somePath)
  have done':t (n+1)=1:=last _ (by omega)
  refine ⟨α,?_,?_⟩
  · rw [start,tail 1 (by rw [done']),t0,done']
    exact congrArg lift closed
  · intro s
    have cover (m:ℕ) (h:s≤t m):s=t 0 ∨ ∃ i<m,s∈Icc (t i) (t (i+1)):=by
      induction m with
      | zero => exact Or.inl (le_antisymm h (t0 ▸ bot_le))
      | succ m ih =>
        by_cases before:s≤t m
        · rcases ih before with base|⟨i,hi,hs⟩
          · exact Or.inl base
          · exact Or.inr ⟨i,by omega,hs⟩
        · exact Or.inr ⟨m,by omega,(not_le.mp before).le,h⟩
    have inside:∃ i<n+1,s∈Icc (t i) (t (i+1)):=by
      rcases cover (n+1) (done' ▸ le_top) with base|result
      · exact ⟨0,by omega,base.ge,base ▸ mon (Nat.zero_le _)⟩
      · exact result
    obtain ⟨i,hi,hs⟩:=inside
    obtain ⟨u,eq⟩:=cells i hi s hs
    have near:dist (F j (α s)) (γ (center i))<ε/2:=by
      rw [←eq]
      exact mem_ball.mp ((edge i hi).somePath_mem u)
    have path:dist (γ (center i)) (γ s)<r (center i)/2:=by
      rw [dist_comm];exact mem_ball.mp (contains i hs)
    exact (dist_triangle _ (γ (center i)) _).trans_lt (by linarith only [near,path,short (center i),ep])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_track_closed_loop_from_short_original_paths
