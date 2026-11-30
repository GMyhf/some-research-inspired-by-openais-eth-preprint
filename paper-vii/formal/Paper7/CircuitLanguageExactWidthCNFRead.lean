import Paper7.CircuitLanguageExactWidthCNFNumbers
import Paper7.CircuitLanguageExactWidthCNFSegment
import Paper7.CircuitLanguageExactWidthNamedRecords

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactWords CompactMemory WitnessFields QuerySegments CompactOutput BitStream

def guard (N q B : Term k):Formula k:=Formula.same false (widthDigit N (q.plus (.constant 1)) B)
theorem guard_value (N q B : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ} (H:Ready raw m (N.eval v) b)
    (small:q.eval v≤bits (N.eval v)):(guard N q B).value v m=true↔q.eval v<2^(B.eval v):=by
  have w:=width_digit N (q.plus (.constant 1)) B v m raw H (by change q.eval v+1≤_;omega)
  change _↔B.eval v<Nat.clog 2 (q.eval v+1) at w
  rw [Nat.lt_clog_iff_pow_lt (by decide:1<2)] at w
  rw [guard,Formula.same_value,decide_eq_true_eq]
  cases e:(widthDigit N (q.plus (.constant 1)) B).value v m <;>simp_all <;>omega

def fieldTest (N s B q : Term k):Formula k:=
  Formula.binary (· && ·) (guard N q B) (ResidueVerdict.every B
    (Formula.binary (· == ·) (.bit (s.up.plus (last k))) ((number N.up B.up q.up).bit (last k))))

theorem field_iff (N s B q : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {xs : Word} {a b : ℕ}
    (H:Ready (NativeBinary.memory xs) m (N.eval v) b) (size_:N.eval v=xs.length)
    (read_:Segment xs (s.eval v) (Code.field (B.eval v) a)) (fit:a<2^(B.eval v))
    (small:q.eval v≤bits (N.eval v)) (bound:B.eval v≤bits (N.eval v)+1):
    (fieldTest N s B q).value v m=true↔q.eval v=a:=by
  rw [fieldTest,Formula.binary_value,Bool.and_eq_true,guard_value _ _ _ _ _ _ H small,ResidueVerdict.every_iff]
  by_cases good:q.eval v<2^(B.eval v)
  · rw [and_iff_right good]
    have each (i : ℕ) (hi:i<B.eval v):
        (Formula.binary (· == ·) (.bit (s.up.plus (last k))) ((number N.up B.up q.up).bit (last k))).value (extend v i) m=true↔
          (FiniteThreshold.digits (B.eval v) a) ⟨i,hi⟩=(FiniteThreshold.digits (B.eval v) (q.eval v)) ⟨i,hi⟩:=by
      let u:=extend v i
      have env:Ready (NativeBinary.memory xs) m (N.up.eval u) b:=by simpa only [u,Term.lifted] using H
      have h:=computed env B.up q.up (by simp only [u,Term.lifted];omega) (by simpa only [u,Term.lifted] using bound) (by simpa only [u,Term.lifted] using good)
      have inside:(last k).eval u<(Code.field (B.up.eval u) (q.up.eval u)).length:=by simp only [u,Term.lifted,last_at,Code.field_length];exact hi
      have bs:((number N.up B.up q.up).bit (last k)).value (extend v i) m=((Code.field (B.eval v) (q.eval v))[i]?).getD false:=calc
        _ = ((Code.field (B.up.eval u) (q.up.eval u))[(last k).eval u]?).getD false:=by rw [List.getElem?_eq_getElem inside];exact h.2 _ inside
        _ = _:=by simp only [u,Term.lifted,last_at]
      rw [List.getElem?_eq_getElem (show i<(Code.field (B.eval v) (q.eval v)).length by simpa only [Code.field_length] using hi),Option.getD_some] at bs
      have st:=segment_on read_ (size_ ▸ H) i (by simpa only [Code.field_length] using hi)
      rw [Formula.binary_value,UniformTableau.bit_value,bs]
      simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,last_at] 
      simp only [st,Code.field,List.getElem_ofFn,beq_iff_eq]
    constructor
    · intro yes
      have eq:FiniteThreshold.digits (B.eval v) a=FiniteThreshold.digits (B.eval v) (q.eval v):=by
        funext i;exact (each i i.isLt).mp (yes i i.isLt)
      have nums:=congrArg FiniteThreshold.number eq
      rw [FiniteThreshold.number_digits _ _ fit,FiniteThreshold.number_digits _ _ good] at nums;exact nums.symm
    · intro eq i hi;apply (each i hi).mpr;rw [eq]
  · simp only [good,false_and,false_iff];intro eq;exact good (eq ▸ fit)

def selectAt (N start B : Term k) (item : Slot (k+1)):Slot k:=
  ExactWidth.Named.chosen N (fieldTest N.up start.up B.up (last k)) item

theorem selected_at (N start B : Term k) (item : Slot (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) {xs : Word} {a b : ℕ}
    (H:Ready (NativeBinary.memory xs) m (N.eval v) b) (sz:N.eval v=xs.length)
    (read_:Segment xs (start.eval v) (Code.field (B.eval v) a)) (fit:a<2^(B.eval v)) (small:a≤N.eval v) (bound:B.eval v≤N.eval v):
    (selectAt N start B item).see v m=item.see (extend v a) m:=by
  apply ExactWidth.Named.unique_choice _ _ _ _ _ _ small
  intro i h
  have env:Ready (NativeBinary.memory xs) m (N.up.eval (extend v i)) b:=by simpa only [Term.lifted] using H
  simpa only [Term.lifted,last_at] using field_iff N.up start.up B.up (last k) (extend v i) m env
    (by simpa only [Term.lifted] using sz) (by simpa only [Term.lifted] using read_)
    (by simpa only [Term.lifted] using fit) (by rw [last_at,Term.lifted];unfold bits;omega)
    (by rw [Term.lifted,Term.lifted];unfold bits;omega)

def selectWidth (N n : Term k) (item : Slot (k+1)):Slot k:=
  ExactWidth.Named.chosen (N.plus (.constant 1)) (widthTest N.up n.up (last k)) item

theorem width_small (n : ℕ):addressWidth n≤n:=by
  rw [addressWidth,Nat.clog_le_iff_le_pow (by decide:1<2)];exact (Nat.lt_two_pow_self (n:=n)).le

theorem selected_width (N n : Term k) (item : Slot (k+1)) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ}
    (H:Ready raw m (N.eval v) b) (bound:n.eval v≤N.eval v+1):
    (selectWidth N n item).see v m=item.see (extend v (addressWidth (n.eval v))) m:=by
  apply ExactWidth.Named.unique_choice _ _ _ _ _ _ ((width_small _).trans bound)
  intro i _
  have env:Ready raw m (N.up.eval (extend v i)) b:=by simpa only [Term.lifted] using H
  simpa only [Term.lifted,last_at] using width_test N.up n.up (last k) (extend v i) m raw env (by rw [Term.lifted,Term.lifted];unfold bits;omega)

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.selected_at
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.selected_width

