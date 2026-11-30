import Paper7.NativeBooleanBinaryCode
import Paper7.NativeArithmeticTransposeAlphabet

/-! Blank suppression removes only unused output cells. Every zero
bit within a genuine seven-track source symbol remains in the file. -/
namespace Paper7.NativeBoolean.BinaryCode
open WordSimulation.MultiTape

def digit (s : Symbol) (h : ℕ):Bool:=digits s ⟨h%7,Nat.mod_lt _ (by decide)⟩
theorem digit_at (s : Symbol) (h : Fin 7) : digit s h.val=digits s h:=by
  unfold digit
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt h.isLt)

theorem symbol_bits (s : Symbol) : (List.range 7).map (digit s)=List.ofFn (digits s):=by
  rw [←UniformTableau.index_range,List.map_map,List.ofFn_eq_map]
  congr 1
  funext h
  exact digit_at s h

theorem symbol_live (s : Symbol) : (List.finRange 7).any (fun h=>digit s h.val)=decide (s≠.blank):=by
  simp only [digit_at]
  cases s with
  | tick|divider|blank=>decide
  | literal b=>cases b <;>decide
  | finish k=>cases k <;>decide

theorem indexed_flatMap (xs : List α) (T : ℕ) (f : α→List β) (fit : xs.length≤T) :
    (List.range T).flatMap (fun i=>(xs[i]?).elim [] f)=xs.flatMap f:=by
  induction xs generalizing T with
  | nil=>simp
  | cons x xs ih=>
    cases T with
    | zero=>simp only [List.length_cons] at fit;omega
    | succ T=>
      rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      simp only [List.getElem?_cons_zero,Option.elim_some,List.getElem?_cons_succ]
      rw [ih T (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using fit)]
      rfl

theorem padded_file (xs : List Symbol) (T : ℕ) (fit : xs.length≤T) (live : Symbol.blank∉xs) :
    (List.range T).flatMap (fun i : ℕ=>if (List.finRange 7).any (fun h=>digit (Streaming.sym .blank xs i) h.val)
      then (List.range 7).map (digit (Streaming.sym .blank xs i)) else [])=
      xs.flatMap (fun s=>List.ofFn (digits s)):=by
  have at_ (i : ℕ) :
      (if (List.finRange 7).any (fun h=>digit (Streaming.sym .blank xs i) h.val)
        then (List.range 7).map (digit (Streaming.sym .blank xs i)) else [])=
      (xs[i]?).elim [] (fun s=>List.ofFn (digits s)):=by
    rw [symbol_live,symbol_bits]
    unfold Streaming.sym
    rw [if_neg (Int.natCast_nonneg i).not_gt,Int.toNat_natCast]
    cases hit:xs[i]? with
    | none=>rfl
    | some s=>
      have nonblank:s≠.blank:=by intro eq;subst s;exact live (List.mem_of_getElem? hit)
      simp only [Option.getD_some,decide_eq_true nonblank,if_true,Option.elim_some]
  exact (congrArg (fun f : ℕ→List Bool => (List.range T).flatMap f) (funext at_)).trans
    (indexed_flatMap xs T _ fit)

#print axioms padded_file
end Paper7.NativeBoolean.BinaryCode
