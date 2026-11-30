import Paper7.NormalBarrierSparseWalshCIWorkSense

/-! The peak records values at the leaves of the actual intermediate
butterfly tables, including recursive transform stages. The signed
source differences lie in {-1,0,1} for every original circuit. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier QuotientRecovery FastWalsh Storage Condenser

def maxLeaf : Table ℤ n→ℤ
  | .leaf z=>|z|
  | .node l r=>max (maxLeaf l) (maxLeaf r)

theorem maxLeaf_iff (T : Table ℤ n) (M : ℤ) : maxLeaf T≤M ↔ ∀i,|get T i|≤M := by
  induction T with
  | leaf z=>exact ⟨fun h _=>h,fun h=>h 0⟩
  | @node n l r a b=>
    rw [maxLeaf,max_le_iff,a,b]
    constructor
    · rintro ⟨L,R⟩ i
      by_cases z:i 0=0 <;> simp only [FastWalsh.get,z,if_true,if_false] <;> first | exact L _ | exact R _
    · intro all_
      exact ⟨fun i=>by simpa only [FastWalsh.get,Fin.cons_zero,if_pos rfl,Fin.tail_cons] using all_ (Fin.cons 0 i),
        fun i=>by simpa [FastWalsh.get] using all_ (Fin.cons 1 i)⟩

theorem fork_leaf (a b : Table ℤ n) :
    maxLeaf (forkJob a b).1.1≤maxLeaf a+maxLeaf b ∧
    maxLeaf (forkJob a b).1.2≤maxLeaf a+maxLeaf b := by
  induction a with
  | leaf x=>cases b with | leaf y=>exact ⟨abs_add_le ..,abs_sub ..⟩
  | @node n l r L R=>cases b with | node u v=>
    obtain ⟨l1,l2⟩:=L u
    obtain ⟨r1,r2⟩:=R v
    have uno:=add_le_add (le_max_left (maxLeaf l) (maxLeaf r)) (le_max_left (maxLeaf u) (maxLeaf v))
    have dos:=add_le_add (le_max_right (maxLeaf l) (maxLeaf r)) (le_max_right (maxLeaf u) (maxLeaf v))
    exact ⟨max_le (l1.trans uno) (r1.trans dos),max_le (l2.trans uno) (r2.trans dos)⟩

def fftPeak : Table ℤ n→ℤ
  | .leaf z=>|z|
  | .node l r=>max (max (fftPeak l) (fftPeak r)) (maxLeaf (fftJob (.node l r)).1)

theorem fft_peak (T : Table ℤ n) :
    maxLeaf (fftJob T).1≤fftPeak T ∧ fftPeak T≤(2:ℤ)^n*maxLeaf T := by
  induction T with
  | leaf z=>exact ⟨le_rfl,by simp [fftPeak,maxLeaf]⟩
  | @node n l r L R=>
    let A:=(2:ℤ)^n*max (maxLeaf l) (maxLeaf r)
    have xl : fftPeak l≤A:=L.2.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
    have xr : fftPeak r≤A:=R.2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
    have non : 0≤A:=by
      have o:= (maxLeaf_iff l _).mp le_rfl (0:X n)
      exact mul_nonneg (by positivity) ((abs_nonneg _).trans (o.trans (le_max_left ..)))
    obtain ⟨lf,rf⟩:=fork_leaf (fftJob l).1 (fftJob r).1
    have both:=add_le_add (L.1.trans xl) (R.1.trans xr)
    have last_ : maxLeaf (fftJob (.node l r)).1≤A+A:=max_le (lf.trans both) (rf.trans both)
    have end_ : (2:ℤ)^(n+1)*maxLeaf (.node l r)=A+A:=by dsimp [A,maxLeaf];ring
    exact ⟨le_max_right ..,end_ ▸ max_le (max_le (by omega) (by omega)) last_⟩

theorem raw_range (C : X w→Job Bool) (bank : Vector (Blocks w m d) q)
    (t : Fin q) (f : Option (Fin w)) (i : X (m*d)) :
    get (access (acquire C bank) t f).1 i=0 ∨ get (access (acquire C bank) t f).1 i=1 := by
  rw [acquired_table,rawStore,stored,(reads ..).1]
  unfold indicator;split <;> simp

theorem acquisition_peak (C : X w→Job Bool) (bank : Vector (Blocks w m d) q) (t : Fin q) (f : Option (Fin w)) :
    let raw:=acquire C bank
    let input:=(build (m*d) (weighted raw t f)).1
    fftPeak input≤(2:ℤ)^(m*d+w) := by
  let raw:=acquire C bank
  let T:=(build (m*d) (weighted raw t f)).1
  have bounded : maxLeaf T≤(2:ℤ)^w := by
    apply (maxLeaf_iff T _).2;intro i
    rw [show get T i=(weighted raw t f i).1 from by simp only [T,build_returns,(reads ..).1],weighted_value]
    have z:=raw_range C bank t none i
    have p:=raw_range C bank t f i
    change get (access raw t none).1 i=0 ∨ get (access raw t none).1 i=1 at z
    change get (access raw t f).1 i=0 ∨ get (access raw t f).1 i=1 at p
    cases f with
    | none=>rcases z with h|h <;> simp [difference,h,abs_of_nonneg (show 0≤(2:ℤ)^w by positivity)]
    | some j=>rcases z with a|a <;> rcases p with b|b <;> simp [difference,a,b,abs_of_nonneg (show 0≤(2:ℤ)^w by positivity)]
  exact (fft_peak T).2.trans ((mul_le_mul_of_nonneg_left bounded (by positivity)).trans_eq (pow_add ..).symm)

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.acquisition_peak
