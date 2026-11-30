import Paper7.OrdinaryMenuPermissionShape
import Paper7.GlobalParityBareSigns

/-! The literal tape reader exhausts two input-length-bounded counters.
Only the actual positive vertex size and the actual copy multiplicity
contribute any output, without an auxiliary header or sign promises. -/
namespace Paper7.OrdinaryMenuPermissionSearch
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages DNNF.Explicit.PinnedFile
open OrdinaryMenuPermissionShape

def leTest (a b : Term k) : Test k := .eq (a.minus b) (.constant 0)
def sq (a : Term k) := a.times a
def succT (a : Term k) := a.plus (.constant 1)
def test (L D K Q : Term k) : Test k :=
  let h := Q.minus (.constant 1)
  .both (.neg (.eq D (.constant 0))) (.both (leTest (sq h) K)
    (.both (leTest K (sq (succT h))) (.eq ((sq D).times (succT K)) L)))

theorem test_value (L D K Q : Term k) (v : Fin k → ℕ)
    (q : Q.eval v = Nat.clog 2 (D.eval v+2)) :
    (test L D K Q).holds v ↔ Fits (L.eval v) (D.eval v) (K.eval v) := by
  simp only [test,Test.holds,leTest,sq,succT,Term.times_value,Term.minus,Term.plus,Term.eval,Bin.eval,
    Nat.sub_eq_zero_iff_le,q,Fits,lower,pow_two,ne_eq,Nat.pos_iff_ne_zero]

private def nTerm (k : ℕ) : Term (k+3) := (index (k:=k)).up.up
private def kTerm (k : ℕ) : Term (k+3) := (index (k:=k+1)).up

def env (v : Fin k → ℕ) (n c : ℕ) := extend (extend (extend v n) c) (Nat.clog 2 (n+2))

def row (L : Term k) (p : ReadPlan (k+3)) : ReadPlan (k+2) :=
  GlobalParityDimensionPlan.measure (((index (k:=k)).up).plus (.constant 2))
    (.when_ (test L.up.up.up (nTerm k) (kTerm k) index) p .none_)

private theorem row_bits (L : Term k) (p : ReadPlan (k+3)) (v : Fin k → ℕ) (m : ℤ → Bool) (i j : ℕ) :
    (row L p).bits (extend (extend v i) j) m =
      if Fits (L.eval v) i j then p.bits (env v i j) m else [] := by
  classical
  have plus : (((index (k:=k)).up).plus (.constant 2)).eval (extend (extend v i) j) = i+2 := by
    change (index (k:=k)).up.eval (extend (extend v i) j) + 2 = _
    rw [Term.lifted,index_value]
  have pos : 0 < (((index (k:=k)).up).plus (.constant 2)).eval (extend (extend v i) j) := by rw [plus];omega
  rw [row,GlobalParityDimensionPlan.measured _ _ _ _ pos,plus,selected]
  let u := env v i j
  have nv : (nTerm k).eval u = i := by simp only [nTerm,u,env,Term.lifted,index_value]
  have cv : (kTerm k).eval u = j := by simp only [kTerm,u,env,Term.lifted,index_value]
  have lv : L.up.up.up.eval u = L.eval v := by simp only [u,env,Term.lifted]
  have qv : index.eval u = Nat.clog 2 ((nTerm k).eval u+2) := by rw [nv];exact index_value .. 
  have iff_ := test_value L.up.up.up (nTerm k) (kTerm k) index u qv
  rw [nv,cv,lv] at iff_
  change (if (test L.up.up.up (nTerm k) (kTerm k) index).holds u then p.bits u m else []) = _
  by_cases yes : Fits (L.eval v) i j
  · rw [if_pos yes,if_pos (iff_.mpr yes)]
  · rw [if_neg yes,if_neg (fun h=>yes (iff_.mp h))]

def scan (L : Term k) (p : ReadPlan (k+3)) : ReadPlan k :=
  .each_ (succT L) (.each_ (succT L.up) (row L p))

theorem scanned (L : Term k) (p : ReadPlan (k+3)) (v : Fin k → ℕ) (m : ℤ → Bool)
    {n : ℕ} (positive : 0 < n) (size_ : L.eval v = length_ n) :
    (scan L p).bits v m = p.bits (env v n (PhysicalCells.printedK n)) m := by
  classical
  let K := PhysicalCells.printedK n
  let B := length_ n+1
  obtain ⟨nlt,klt⟩ := in_range positive
  rw [scan,each_bits]
  change (List.range (L.eval v+1)).flatMap _ = _
  rw [size_]
  calc
    _ = (List.range B).flatMap (fun i=>if i=n then p.bits (env v i K) m else []) := by
      apply List.flatMap_congr
      intro i _
      rw [each_bits]
      change (List.range (L.up.eval (extend v i)+1)).flatMap _ = _
      rw [Term.lifted,size_]
      calc
        _ = (List.range B).flatMap (fun j=>if i=n ∧ j=K then p.bits (env v i j) m else []) := by
          apply List.flatMap_congr
          intro j _
          rw [row_bits,size_]
          by_cases hit : i=n ∧ j=K
          · rw [if_pos hit,if_pos ((exact_ positive i j).mpr hit)]
          · rw [if_neg hit,if_neg (fun ok=>hit ((exact_ positive i j).mp ok))]
        _ = _ := by
          by_cases hit : i=n
          · subst i
            simpa only [true_and,if_true] using (one_at B K klt (fun j=>p.bits (env v n j) m))
          · rw [if_neg hit]
            exact List.flatMap_eq_nil_iff.mpr (fun j _=>if_neg (fun yes=>hit yes.1))
    _ = _ := one_at B n nlt _

#print axioms scanned
end Paper7.OrdinaryMenuPermissionSearch
