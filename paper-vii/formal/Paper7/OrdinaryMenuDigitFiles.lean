import Paper7.OrdinaryMenuFilterFiles
import Paper7.FinitePrecisionSlotSegments
import Paper7.NativePublicNumberFiles
import Paper7.NativeValueChoiceBudgets

/-! Binary ordinal operations used to describe the signed marker graph:
read any base-`2^k` coordinate, write a word from its coordinates and
select the two oriented symbols using the real physical slot's digit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.DigitFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped BigOperators Classical
attribute [local irreducible] Prints Computes
variable {X:Type} {s:X→Files.Word}
theorem power {k C:X→ℕ}(fit:∀p,2^k p≤C p)(arg:Num s k)(bound:Num s C):Num s (fun p=>2^k p):=
  NativePublicNumbers.power_from s k C fit arg bound
theorem radix (k:ℕ){i limit:X→ℕ}(room:∀p,i p≤limit p)(ix:Num s i)(cap:Num s (fun p=>(2^k)^limit p)):
    Num s (fun p=>(2^k)^i p):=by
  have z:=power (k:=fun p=>k*i p) (C:=fun p=>(2^k)^limit p)
    (fun p=>by rw [pow_mul];exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (room p))
    (Capped.totalize (mul (const s k) ix.computes)) cap
  exact z.congr (fun p=>congrArg tally (pow_mul ..))

theorem coordinate (k:ℕ){n:X→ℕ}(f:(p:X)→Fin (n p)→Fin (2^k))(j:(p:X)→Fin (n p))
    (id_:Num s (fun p=>(finFunctionFinEquiv (f p)).val))(bit_:Num s (fun p=>(j p).val))(cap:Num s (fun p=>(2^k)^n p)):
    Num s (fun p=>(f p (j p)).val):=by
  have pw:=radix k (fun p=>(j p).isLt.le) bit_ cap
  let v:=Capped.totalize (rem_ (quot id_.computes pw.computes (fun _=>Nat.pow_pos (Nat.two_pow_pos _))) (const s (2^k)) (fun _=>Nat.two_pow_pos _))
  apply v.congr;intro p;apply congrArg tally
  have h:=congrArg (fun f:Fin (n p)→Fin (2^k)=>(f (j p)).val) (finFunctionFinEquiv.symm_apply_apply (f p))
  exact h
theorem encoded (k:ℕ){n:X→ℕ}(f:(p:X)→Fin (n p)→Fin (2^k))(count:Num s n)
    (cap:Num s (fun p=>(2^k)^n p))(read_:Num (indexed s n) (fun q:At n=>(f q.1 q.2).val)):
    Num s (fun p=>(finFunctionFinEquiv (f p)).val):=by
  let S:=indexed s n
  have cum:=radix (s:=S) k (fun q:At n=>q.2.isLt.le) (copy S).second ((copy S).first.then_ (cap.reindex Sigma.fst))
  have one:=Capped.totalize (mul read_.computes cum.computes)
  exact (ChoiceGrid.sum_file (fun p i=>(f p i).val*(2^k)^i.val) count one).congr (fun p=>congrArg tally (finFunctionFinEquiv_apply _).symm)

theorem testbit {i n x:X→ℕ}(hx:Num s x)(hi:Num s i)(cap:Num s (fun p=>2^n p))(room:∀p,i p≤n p):
    Flag s (fun p=>(x p).testBit (i p)):=by
  have step:=power (fun p=>Nat.pow_le_pow_right (by decide:0<2) (room p)) hi cap
  have bit:=Capped.totalize (rem_ (quot hx.computes step.computes (fun _=>Nat.two_pow_pos _)) (const s 2) (fun _=>by decide))
  apply (Capped.totalize (equals bit.computes (const s 1))).congr
  intro p;apply congrArg (fun z:Bool=>[z]);exact Nat.testBit_eq_decide_div_mod_eq.symm

theorem turn (k:ℕ){n:X→ℕ}(a b:(p:X)→Fin (n p)→Fin (2^k))(slot:(p:X)→Fin (2^n p))
    (count:Num s n)(left:Num s (fun p=>(finFunctionFinEquiv (a p)).val))(right:Num s (fun p=>(finFunctionFinEquiv (b p)).val))
    (cap:Num s (fun p=>(2^k)^n p))(bits:Num s (fun p=>2^n p))(slot_:Num s (fun p=>(slot p).val)):
    Num s (fun p=>(finFunctionFinEquiv (SourceSeats.turn (slot p) (a p,b p)).1).val):=by
  let S:=indexed s n
  have get (f:(p:X)→Fin (n p)→Fin (2^k)) (h:Num s (fun p=>(finFunctionFinEquiv (f p)).val)):
      Num S (fun q:At n=>(f q.1 q.2).val):=
    coordinate k (fun q:At n=>f q.1) Sigma.snd ((copy S).first.then_ (h.reindex Sigma.fst)) (copy S).second ((copy S).first.then_ (cap.reindex Sigma.fst))
  have swap:=testbit ((copy S).first.then_ (slot_.reindex Sigma.fst)) (copy S).second
    ((copy S).first.then_ (bits.reindex Sigma.fst)) (fun q:At n=>q.2.isLt.le)
  apply encoded k _ count cap
  apply (NativeDfsLeaf.MaskFile.choose swap (get b right) (get a left)).congr;intro q
  change (if (slot q.1).val.testBit q.2.val then tally (b q.1 q.2).val else tally (a q.1 q.2).val)=_
  simp only [SourceSeats.turn,ExposureSeats.digit_bit];split <;>rfl
end Paper7.OrdinaryMenuPublic.DigitFiles
#print axioms Paper7.OrdinaryMenuPublic.DigitFiles.coordinate
#print axioms Paper7.OrdinaryMenuPublic.DigitFiles.turn
