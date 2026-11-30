import Paper7.AL2IndexedRows

/-! Seven fixed branches process the numerical values and the error
flag of every small-state row. Both ports are read from the same record. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files NativeBinary
open RegionHierarchy.Square.Arithmetic (bits)
open FinitePrecision (Word)

private structure Operands {α:Type} (k:Kind) (s:α→Files.Word) (r:α→Data):Prop where
  demand : Prints s (fun i=>tally (r i).h)
  extra_ : Prints s (fun i=>tally (r i).a)
  left : Prints s (fun i=>bits (arity k (r i).h (r i).a).1 (r i).x)
  right : Prints s (fun i=>bits (arity k (r i).h (r i).a).2 (r i).y)

private theorem fields {α:Type} (k:Kind) (s:α→Files.Word) (r:α→Data)
    (input:Prints s (body k∘r)):Operands k s r:=
  ⟨input.first,input.second.first,input.second.second.first,input.second.second.second⟩

private theorem check {α:Type} (k:Kind) (s:α→Files.Word) (r:α→Data) (z:Operands k s r):
    Prints s (fun i=>[good k (r i)]) := by
  cases k with
  | add | sub | mul | extend=>exact constant _ [true]
  | inverse=>exact odd_test s _ _ z.left
  | shift=>
    have lo:=split_residue s (fun i=>(r i).a) (fun i=>(r i).h) (fun i=>(r i).x) z.extra_ z.left
    exact divisible s _ _ lo.first
  | division=>
    have x:=split_residue s (fun i=>(r i).a) (fun i=>(r i).h) (fun i=>(r i).x) z.extra_ z.left
    have y:=split_residue s (fun i=>(r i).a) (fun i=>(r i).h) (fun i=>(r i).y) z.extra_ z.right
    exact both_tests (both_tests (divisible s _ _ x.first) (divisible s _ _ y.first)) (odd_test s _ _ y.second)

private theorem evaluate {α:Type} (k:Kind) (s:α→Files.Word) (r:α→Data) (z:Operands k s r)
    (ok:∀i,good k (r i)=true):
    Prints s (fun i=>encode (r i).h (value k (r i))):=by
  cases k with
  | add=>exact ring_table s _ _ _ .add z.left z.right
  | sub=>exact ring_table s _ _ _ .sub z.left z.right
  | mul=>exact ring_table s _ _ _ .mul z.left z.right
  | inverse=>exact invert s _ _ z.left (fun i=>of_decide_eq_true (ok i))
  | extend=>
    apply (pad_residue s (fun i=>(r i).h) (fun i=>min (r i).h (r i).a) (fun i=>(r i).x)
      (fun _=>min_le_left ..) z.demand z.left).congr
    intro i;exact (encode_cast ..).symm
  | shift=>
    have hi:=split_residue s (fun i=>(r i).a) (fun i=>(r i).h) (fun i=>(r i).x) z.extra_ z.left
    apply hi.second.congr;intro i;exact (encode_cast ..).symm
  | division=>
    let h:=fun i=>(r i).h;let a:=fun i=>(r i).a;let x:=fun i=>(r i).x;let y:=fun i=>(r i).y
    let b:=fun i=>y i/2^a i
    have xsplit:=split_residue s a h x z.extra_ z.left
    have ysplit:=split_residue s a h y z.extra_ z.right
    have unit_:∀i,h i=0 ∨ Odd (b i):=by
      intro i;have flag:=ok i
      exact of_decide_eq_true ((Bool.and_eq_true_iff.mp flag).2)
    let den:=fun i=>Ring.inverse ((b i:ℕ):Word (h i))
    have inverse_:Prints s (fun i=>bits (h i) (den i).val):=invert s h b ysplit.second unit_
    apply (ring_table s h (fun i=>x i/2^a i) (fun i=>(den i).val) .mul xsplit.second inverse_).congr
    intro i
    change encode (h i) (((x i/2^a i:ℕ):Word (h i))*((den i).val:Word (h i)))=_
    rw [ZMod.natCast_zmod_val];rfl

theorem cell (k:Kind):Prints (body k) (output k):=by
  let s:=body k
  have flag:Prints s (fun r=>[good k r]):=check k s id (fields k s id (copy s))
  apply chooseOn s (output k) (good k) flag
  · let live:=fun r:{r:Data // good k r=true}=>r.val
    have view:=fields k (s∘live) live ((copy s).reindex live)
    apply ((evaluate k _ live view (fun i=>i.property)).tag true).congr
    intro i;simp only [Function.comp_apply,output,i.property,if_true,live]
  · apply (constant _ [false]).congr;intro i
    simp only [Function.comp_apply,output,i.property,Bool.false_eq_true,if_false]

end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.cell
