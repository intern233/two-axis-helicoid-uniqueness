import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

def regularizedPhysicalRadialTilt (y n:E3):ℝ:=(1+(inner ℝ y n)^2)/(1+‖y‖^2)^2

theorem rescaled_original_radial_tilt (y n:E3) {a:ℝ} (pos:0<a):
    regularizedPhysicalRadialTilt y n/a^2=
      (a^2+(inner ℝ (a • y) n)^2)/(a^2+‖a • y‖^2)^2:=by
  rw [regularizedPhysicalRadialTilt,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  have h:0<1+‖y‖^2:=by positivity
  have c:a^2+(a*‖y‖)^2=a^2*(1+‖y‖^2):=by ring
  rw [c]
  field_simp [pos.ne',h.ne']

/-- A positive radial tilt at the true limiting tangent plane forces
the scale-normalized logarithmic energy density of the fixed original
surface to be uniformly positive throughout a whole physical ball.
The sign of the original unit normal is immaterial. -/
theorem raw_nonzero_limit_tilt_gives_positive_original_radial_density
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S) (nz:x≠0)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (tilt:inner ℝ x (euclideanUnitChartNormal (A.patches x hx).position 0)≠0):
    ∃ r b:ℝ,0<r ∧ 0<b ∧ ∀ᶠ j in (l:Filter ℕ),∀ p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<r→
      b*(a j)^2≤regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position p)) (N p):=by
  let X:=coordinateToEuclidean ∘ s.position
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  let d:ℝ:=(inner ℝ x n)^2/(‖x‖^2)^2
  have dp:0<d:=div_pos (sq_pos_of_ne_zero tilt) (sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr nz)))
  let b:=d/2
  have ap:Tendsto a (l:Filter ℕ) (𝓝 0):=shrinks.mono_left finer
  have test (p:ℕ→s.carrier) (cv:Tendsto (fun j=>a j • X (p j)) (l:Filter ℕ) (𝓝 x)):
      ∀ᶠ j in (l:Filter ℕ),b*(a j)^2≤regularizedPhysicalRadialTilt (X (p j)) (N (p j)):=by
    obtain ⟨σ,sign,nn⟩:=regular_seq_unit_normal_tendsto unit orth A finer regular hits outside hx cv
    have innerLim:Tendsto (fun j=>(inner ℝ (a j • X (p j)) (N (p j)))^2) (l:Filter ℕ) (𝓝 ((inner ℝ x n)^2)):=by
      have t:=(cv.inner (𝕜:=ℝ) nn).pow 2
      rcases sign with rfl|rfl
      · simpa only [one_smul] using t
      · simpa only [neg_one_smul,inner_neg_right,neg_sq] using t
    have den:Tendsto (fun j=>((a j)^2+‖a j • X (p j)‖^2)^2) (l:Filter ℕ) (𝓝 ((‖x‖^2)^2)):=by
      simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] using ((ap.pow 2).add (cv.norm.pow 2)).pow 2
    have num:Tendsto (fun j=>(a j)^2+(inner ℝ (a j • X (p j)) (N (p j)))^2) (l:Filter ℕ) (𝓝 ((inner ℝ x n)^2)):=by
      simpa using (ap.pow 2).add innerLim
    have td:=num.div den (pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)))
    have above:=td.eventually (Ioi_mem_nhds (show b<d from half_lt_self dp))
    filter_upwards [above] with j h
    apply (le_div_iff₀ (sq_pos_of_pos (A.positive j))).mp
    rw [rescaled_original_radial_tilt _ _ (A.positive j)]
    exact h.le
  obtain ⟨r,rp,tail⟩:=uniform_physical_neighborhood_of_all_selected_points finer (fun j p=>a j • X p)
    (fun j p=>b*(a j)^2≤regularizedPhysicalRadialTilt (X p) (N p)) test
  exact ⟨r,b,rp,half_pos dp,tail⟩
end
end TwoAxisHelicoid.Paper
