import Paper7.GlobalParitySignedBinary

/-! A polynomial-size copy of the physical pin file preserves its initial
data cells and makes its two header quantities available from the length.
The input multiplicity is the literal number of sign records. -/
namespace Paper7.OrdinaryMenuPublic.PermissionDimensions
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
open DNNF.Explicit.PinnedFile

def count (d k : ℕ) : ℕ := d*d*(k+1)
def size (d k : ℕ) : ℕ := (count d k+1)^2+d

theorem d_bound (d k : ℕ) : d ≤ count d k := by
  cases d with
  | zero => simp [count]
  | succ d =>
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ d)).trans
      (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ k))

theorem count_bound (d k : ℕ) : count d k ≤ size d k := by
  unfold size; nlinarith [Nat.zero_le d, Nat.zero_le (count d k)]

theorem k_bound {d : ℕ} (pos : 0 < d) (k : ℕ) : k < size d k + 1 := by
  have h : 1 ≤ d*d := Nat.mul_pos pos pos
  have c : k+1 ≤ count d k := by
    simpa only [Nat.one_mul,count] using Nat.mul_le_mul_right (k+1) h
  exact Nat.lt_succ_of_le ((Nat.le_succ k).trans (c.trans (count_bound d k)))

private theorem ordered {a b t : ℕ} (lt_ : a < b) (h : t ≤ a) :
    (a+1)^2+t < (b+1)^2 := by
  have step_ : a+2 ≤ b+1 := by omega
  have bound := Nat.pow_le_pow_left step_ 2
  nlinarith

theorem inject {d k n u : ℕ} (pos : 0 < d) (h : size n u = size d k) :
    n = d ∧ u = k := by
  have same : count n u = count d k := by
    rcases lt_trichotomy (count n u) (count d k) with lt_|eq_|gt_
    · have left := ordered lt_ (d_bound n u); unfold size at h; omega
    · exact eq_
    · have right := ordered gt_ (d_bound d k); unfold size at h; omega
  unfold size at h
  rw [same] at h
  have nd : n = d := by omega
  subst n
  have kk := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pos pos) same
  exact ⟨rfl, Nat.succ.inj kk⟩

def dim : Term 3 := (index (k:=1)).up
def number (d k : Term h) : Term h :=
  let s := ((d.times d).times (k.plus (.constant 1))).plus (.constant 1)
  (s.times s).plus d
def len : Term 3 := lengthTerm.up.up
def checked (p : ReadPlan 3) : ReadPlan 3 := .when_ (.eq (number dim index) len) p .none_
def enumerate (p : ReadPlan 3) : ReadPlan 1 :=
  .each_ (lengthTerm.plus (.constant 1))
    (.each_ (lengthTerm.up.plus (.constant 1)) (checked p))
def env (d k : ℕ) : Fin 3 → ℕ := extend (extend (fun _ : Fin 1 => size d k) d) k

private theorem evaluated (a b : Term h) (v : Fin h → ℕ) :
    (number a b).eval v = size (a.eval v) (b.eval v) := by
  simp only [number,Term.plus,Term.eval,Bin.eval,Term.times_value,size,count,pow_two]

private theorem one (p : ReadPlan 3) (d k i j : ℕ) (m : ℤ → Bool) (hd : 0 < d) :
    (checked p).bits (extend (extend (fun _ : Fin 1 => size d k) i) j) m =
      if i = d ∧ j = k then p.bits (extend (extend (fun _ : Fin 1 => size d k) i) j) m else [] := by
  classical
  rw [checked,selected]
  simp only [Test.holds,evaluated,dim,len,Term.lifted,index_value]
  change (if size i j = size d k then _ else [])=_
  have iff_ : size i j = size d k ↔ i=d ∧ j=k :=
    ⟨inject hd, fun h => by rw [h.1,h.2]⟩
  by_cases hit : i=d ∧ j=k
  · rw [if_pos hit,if_pos (iff_.mpr hit)]
  · rw [if_neg hit,if_neg (fun same => hit (iff_.mp same))]

theorem recovered (p : ReadPlan 3) (d k : ℕ) (m : ℤ → Bool) (hd : 0 < d) :
    (enumerate p).bits (fun _ : Fin 1 => size d k) m = p.bits (env d k) m := by
  classical
  let n := size d k+1
  have good_i : d<n := Nat.lt_succ_of_le ((d_bound d k).trans (count_bound d k))
  have good_j : k<n := k_bound hd k
  let v := fun _ : Fin 1 => size d k
  let row := fun i j => p.bits (extend (extend v i) j) m
  have inner (i : ℕ) : (List.range n).flatMap
      (fun j => (checked p).bits (extend (extend v i) j) m) =
      if i=d then row i k else [] := by
    calc
      _ = (List.range n).flatMap (fun j => if i=d ∧ j=k then row i j else []) := by
        apply List.flatMap_congr; intro j _
        exact one p d k i j m hd
      _ = _ := by
        by_cases hit : i=d
        · subst i
          simpa using (one_at n k good_j (row d))
        · simp [hit]
  rw [enumerate,each_bits]
  calc
    _ = (List.range n).flatMap (fun i=>if i=d then row i k else []) := by
      apply List.flatMap_congr; intro i _
      rw [each_bits]; exact inner i
    _ = _ := one_at n d good_i (fun i=>row i k)

end Paper7.OrdinaryMenuPublic.PermissionDimensions
#print axioms Paper7.OrdinaryMenuPublic.PermissionDimensions.recovered
