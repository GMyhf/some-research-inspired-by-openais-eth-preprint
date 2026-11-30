import Paper7.MainUniformLabelNumbers
import Paper7.NativeValueMenuLoop

/-! Actual ordinary-file Boolean tables. The table constructor invokes
the same finite-control batch machine on every indexed record, including
an empty table. Lookup computes the offset, copies the physical cell and
tests that cell. No table oracle or circuit-construction premise occurs. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files NativeMoment
open MainUniform MainUniform.Numbers

def bitNat (b:Bool):ℕ:=if b then 1 else 0
def bits (n:ℕ) (f:ℕ→Bool):Word:=blocks n (fun j=>[f j])

theorem bits_size (n:ℕ) (f:ℕ→Bool):(bits n f).length=n:=by
  simpa only [Nat.mul_one] using blocks_length 1 n (fun j=>[f j]) (fun _=>rfl)

theorem bits_bank (n:ℕ) (f:ℕ→Bool):bits n f=bank 1 n (fun j=>bitNat (f j)):=by
  unfold bits bank
  congr 1
  funext j
  cases h:f j <;>simp only [h,bitNat,cell] <;>rfl

theorem collected {α:Type} (s:α→Word) (n:α→ℕ) (f:α→ℕ→Word)
    (count_:N s n)
    (entry:Computes (fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val))
      (fun p=>f p.1 p.2.val)):
    Computes s (fun x=>NativeDfsBatch.collected (f x) (n x)):=by
  let ctx:=fun x=>pair (s x) (tally (n x))
  have read_:Computes (fun p:Σx,Fin (n x)=>pair (ctx p.1) (tally p.2.val))
      (fun p=>pair (s p.1) (tally p.2.val)):=
    (copy _).computes.first.first.both (copy _).computes.second
  exact ((copy s).computes.both count_).then_
    (NativeValueOracle.collected ctx n f (copy ctx).second (read_.then_ entry))

theorem tabulate {α:Type} (s:α→Word) (n:α→ℕ) (f:α→ℕ→Bool)
    (count_:N s n)
    (entry:Computes (fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val))
      (fun p=>[f p.1 p.2.val])):
    Computes s (fun x=>bits (n x) (f x)):=
  collected s n (fun x j=>[f x j]) count_ entry

theorem lookup {α:Type} {s:α→Word} (n k:α→ℕ) (f:α→ℕ→Bool)
    (inside:∀x,k x<n x) (ix:N s k)
    (raw:Computes s (fun x=>bits (n x) (f x))):
    Computes s (fun x=>[f x (k x)]):=by
  have val:N s (fun x=>bitNat (f x (k x))):=
    read (fun _=>1) n k (fun x j=>bitNat (f x j)) inside
      (fun x=>by dsimp only;cases f x (k x) <;>simp [bitNat]) (const s 1) ix
      (raw.congr (fun x=>bits_bank _ _))
  apply (lt_ (const s 0) val).congr
  intro x
  change [decide (0<bitNat (f x (k x)))]=[f x (k x)]
  cases f x (k x) <;>rfl

theorem negate {α:Type} {s:α→Word} {f:α→Bool}
    (h:Computes s (fun x=>[f x])):Computes s (fun x=>[!(f x)]):=by
  exact h.then_ ((substitute (fun x=>[f x]) (fun b=>[!b])).computes.congr
    (fun x=>by simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]))

theorem and_ {α:Type} {s:α→Word} {f g:α→Bool}
    (a:Computes s (fun x=>[f x])) (b:Computes s (fun x=>[g x])):
    Computes s (fun x=>[f x && g x]):=by
  apply (Loops.choose a b (constant s [false]).computes).congr
  intro x;cases f x <;>rfl

theorem or_ {α:Type} {s:α→Word} {f g:α→Bool}
    (a:Computes s (fun x=>[f x])) (b:Computes s (fun x=>[g x])):
    Computes s (fun x=>[f x || g x]):=by
  apply (Loops.choose a (constant s [true]).computes b).congr
  intro x;cases f x <;>rfl

theorem any_ {α:Type} {s:α→Word} (n:α→ℕ) (f:α→ℕ→Bool)
    (raw:Computes s (fun x=>bits (n x) (f x))):
    Computes s (fun x=>[decide (∃j<n x,f x j=true)]):=by
  let word:=fun x=>bits (n x) (f x)
  have test:Prints word (fun x=>if ((word x).flatMap keep).length=0 then [false] else [true]):=
    (substitute word keep).ifEmpty (constant word [false]) (constant word [true])
  apply (raw.then_ test.computes).congr
  intro x
  have empty:((word x).flatMap keep).length=0 ↔ ¬∃j<n x,f x j=true:=by
    simp only [List.length_eq_zero_iff,word,bits,blocks,List.flatMap_eq_nil_iff]
    simp [keep,List.mem_flatMap]
  by_cases h:∃j<n x,f x j=true
  · simp only [empty,h,not_true_eq_false,if_false,decide_true]
  · simp only [empty,h,not_false_eq_true,if_true,decide_false]

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.tabulate
#print axioms Paper7.PermissionBridgeOrdinary.lookup
#print axioms Paper7.PermissionBridgeOrdinary.any_
