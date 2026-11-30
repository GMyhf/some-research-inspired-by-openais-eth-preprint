import NativeSharpAdapter
import Paper7.NativeDfsPolynomialFiles

/-! Byte ingress for one compact wire word. It uses the actual input
bits and appends zero bits; never re-encodes the rank through unary. -/
noncomputable section
namespace SharpETH.Compact.NativeRankIngress
open Paper7 NativeDfsControl.Files NativeBinary
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem zero_low (more : Nat) : lowBits more 0 = List.replicate more false := by
  induction more <;> simp_all [lowBits,List.replicate_succ]

theorem low_append (raw : List Bool) (more : Nat) :
    lowBits (raw.length+more) (lowNum raw) = raw++List.replicate more false := by
  induction raw with
  | nil => simpa [lowNum] using zero_low more
  | cons a xs ih =>
    have h := lowBits_lowNum (a::xs)
    rw [List.length_cons,lowBits,lowNum] at h
    have bit := (List.cons.inj h).1
    have tail : (a.toNat+2*lowNum xs)/2=lowNum xs := by
      cases a <;> simp
      omega
    rw [List.length_cons,show xs.length+1+more=(xs.length+more)+1 by omega,lowBits,lowNum,
      bit,tail,ih,List.cons_append]

theorem clog_le (N d : Nat) : Nat.clog 2 (N.choose d) ≤ N :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.choose_le_two_pow _ _)

theorem widened_value (p : Nat) (raw : List Bool) (size : raw.length≤p) :
    ((lowNum raw : Nat) : FinitePrecision.Word p).val = lowNum raw := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt
    ((lowNum_range raw).trans_le (Nat.pow_le_pow_right (by decide) size))]

theorem widen_bits (p : Nat) (raw : List Bool) (size : raw.length≤p) :
    encode p ((lowNum raw : Nat) : FinitePrecision.Word p) =
      raw++List.replicate (p-raw.length) false := by
  rw [encode,widened_value p raw size,low_digits,←lowBits_matches_native]
  have same : raw.length+(p-raw.length)=p := by omega
  calc
    lowBits p (lowNum raw) = lowBits (raw.length+(p-raw.length)) (lowNum raw) :=
      congrArg (fun q=>lowBits q (lowNum raw)) same.symm
    _ = _ := low_append raw (p-raw.length)

theorem pad_printed {J : Type} {src : J→List Bool} {p : J→Nat} {raw : J→List Bool}
    (P : Prints src (fun j=>tally (p j))) (R : Prints src raw)
    (size : ∀j,(raw j).length≤p j) :
    Prints src (fun j=>encode (p j) (lowNum (raw j) : FinitePrecision.Word (p j))) := by
  let nums : J→Fin 2→Nat := fun j=>![p j,(raw j).length]
  have args (i : Fin 2) : Prints src (fun j=>tally (nums j i)) := by
    fin_cases i
    · exact P
    · exact R.length_
  have zeros := (term src (by decide : 2≤252) nums args ((Term.var 0).minus (.var 1))).then_
    (substitute (fun j=>tally (p j-(raw j).length)) (fun _=>[false]))
  apply (R.append zeros).congr
  intro j
  rw [widen_bits _ _ (size j),←List.map_eq_flatMap,List.map_const']
  simp only [tally,List.length_replicate]

#print axioms clog_le
#print axioms widened_value
#print axioms pad_printed
end SharpETH.Compact.NativeRankIngress
