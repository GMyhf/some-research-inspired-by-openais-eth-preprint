import Paper7.OrdinaryMenuDigitFiles
import Paper7.OrdinaryMenuPublicRank
import Paper7.AlgebraSourceSeating

/-! A slot name is the public mixed-radix ordinal of its two base words,
copy, quadrant and physical slot. Both oriented full word labels can be
computed from that single printed name. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.SeatFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SourceSeats
attribute [local irreducible] Prints Computes
def order (a b:ℕ):Order (Seat a 64 b):=
  ((((Order.digits a 64).prod (Order.digits a 64)).prod ((Order.fin b).prod (Order.fin 4))).prod (Order.fin (2^a)))
structure Entry where
  a:ℕ
  b:ℕ
  z:Seat a 64 b
namespace Entry
abbrev w(p:Entry):=64^p.a
abbrev L(p:Entry):=2^p.a
def dim(p:Entry):=pair (pair (tally p.a) (tally p.b)) (pair (tally p.w) (tally p.L))
def ord(p:Entry):=(order p.a p.b).name.symm p.z
def source(p:Entry):=pair p.dim (tally p.ord.val)
def left(p:Entry):=(finFunctionFinEquiv p.z.1.1.1).val
def right(p:Entry):=(finFunctionFinEquiv p.z.1.1.2).val
def multiplicity(p:Entry):=p.b*4
def block(p:Entry):=p.z.1.2.2.val+4*p.z.1.2.1.val
def side(p:Entry):=p.right+p.w*p.left
def page(p:Entry):=p.block+p.multiplicity*p.side
theorem ordinal(p:Entry):p.ord.val=p.z.2.val+p.L*p.page:=rfl
theorem block_fit(p:Entry):p.block<p.multiplicity:=
  (finProdFinEquiv p.z.1.2).isLt
theorem page_div(p:Entry):p.ord.val/p.L=p.page:=by
  rw [ordinal,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt p.z.2.isLt,Nat.zero_add]
theorem page_rem(p:Entry):p.ord.val%p.L=p.z.2.val:=by
  rw [ordinal,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.z.2.isLt]
theorem cell_div(p:Entry):p.page/p.multiplicity=p.side:=by
  have pos:=lt_of_le_of_lt (Nat.zero_le _) p.block_fit
  rw [page,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt p.block_fit,Nat.zero_add]
theorem cell_rem(p:Entry):p.page%p.multiplicity=p.block:=by
  rw [page,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.block_fit]
theorem sides(p:Entry):p.side/p.w=p.left ∧ p.side%p.w=p.right:=by
  have hr:p.right<p.w:=(finFunctionFinEquiv p.z.1.1.2).isLt
  have pos:0<p.w:=Nat.pow_pos (by decide)
  constructor
  · rw [side,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hr,Nat.zero_add]
  · rw [side,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
theorem fields_:Num source Entry.a ∧ Num source Entry.b ∧ Num source w ∧ Num source L:=
  let z:=copy source;⟨z.first.first.first,z.first.first.second,z.first.second.first,z.first.second.second⟩
theorem page_file:Num source page:=
  (Capped.totalize (quot (copy source).second.computes fields_.2.2.2.computes (fun _=>Nat.two_pow_pos _))).congr
    (fun x=>congrArg tally x.page_div)
theorem slot:Num source (fun p=>p.z.2.val):=
  (Capped.totalize (rem_ (copy source).second.computes fields_.2.2.2.computes (fun _=>Nat.two_pow_pos _))).congr
    (fun x=>congrArg tally x.page_rem)
theorem copies_:Num source multiplicity:=Capped.totalize (mul fields_.2.1.computes (const source 4))
theorem cellNum:Num source side:=
  (Capped.totalize (quot page_file.computes copies_.computes (fun p=>(Nat.zero_le _).trans_lt p.block_fit))).congr
    (fun x=>congrArg tally x.cell_div)
theorem blockNum:Num source block:=
  (Capped.totalize (rem_ page_file.computes copies_.computes (fun p=>(Nat.zero_le _).trans_lt p.block_fit))).congr
    (fun x=>congrArg tally x.cell_rem)
theorem leftNum:Num source left:=
  (Capped.totalize (quot cellNum.computes fields_.2.2.1.computes (fun _=>Nat.pow_pos (by decide)))).congr
    (fun x=>congrArg tally x.sides.1)
theorem rightNum:Num source right:=
  (Capped.totalize (rem_ cellNum.computes fields_.2.2.1.computes (fun _=>Nat.pow_pos (by decide)))).congr
    (fun x=>congrArg tally x.sides.2)
theorem oriented (b:Bool):Num source (fun x=>(finFunctionFinEquiv (if b then (SourceSeats.cell x.z).1 else (SourceSeats.cell x.z).2)).val):=
  by
    let l:=fun p:Entry=>p.z.1.1.1;let r:=fun p:Entry=>p.z.1.1.2
    cases b with
    | true=>exact DigitFiles.turn 6 l r (fun p=>p.z.2) fields_.1 leftNum rightNum fields_.2.2.1 fields_.2.2.2 slot
    | false=>
      apply (DigitFiles.turn 6 r l (fun p=>p.z.2) fields_.1 rightNum leftNum fields_.2.2.1 fields_.2.2.2 slot).congr
      intro p;apply congrArg tally;apply congrArg (fun f:Fin p.a→Fin 64=>(finFunctionFinEquiv f).val)
      funext i;dsimp [r,l,SourceSeats.cell,SourceSeats.turn]
end Entry
end Paper7.OrdinaryMenuPublic.SeatFiles
#print axioms Paper7.OrdinaryMenuPublic.SeatFiles.Entry.oriented
