import Paper7.AlgebraPermissionJetLinearCells

/-! Construct the actual unit vector, including all zero coordinates.
The zero word used as the source of each ripple is cleared on tape. -/
namespace Paper7.PermissionJetSeedFile
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetProductCell
  PermissionJetLinearCells CounterCode.Stmt.Emitter
def digits (w:ℕ) (i:ℕ):Word w:=if i=0 then 1 else 0
def piece (w n z d i:ℕ):List Row:=addRows w z z (reg w d i) (reg w d n+4) (decide (i=0))
def full (w n z d:ℕ):List Row:=zeroRows w z++(List.range n).flatMap (piece w n z d)

theorem effect (w n z d:ℕ) (m:ℤ→Bool) (room:z+w≤d):
    let out:=rows 0 m (full w n z d)
    (∀j:ℕ,j<z → out j=m j) ∧ packed w n d out (digits w):=by
  let first_:=rows 0 m (zeroRows w z)
  have zero:=zero_word w z m
  have old:∀j:ℕ,j<z → first_ j=m j:=map_old w _ _ z _ m
  let stages:=piece w n z d
  have one (i:ℕ) (hi:i<n) (b:ℤ→Bool) (low:∀j:ℕ,j<d → b j=first_ j):
      let o:=rows 0 b (stages i)
      (∀j:ℕ,j<d+w*i → o j=b j) ∧ view o (d+w*i) w=encode w (digits w i):=by
    let p:=reg w d i
    have in_:view b z w=encode w 0:=(below_view first_ b d z w low room).trans zero
    have natural:view b z w=BitStream.low w 0 []:=by simpa only [encode,ZMod.val_zero] using in_
    have feeds:z+w≤p:=room.trans (Nat.le_add_right _ _)
    have slots:p+w≤reg w d n+4:=(after w d i n hi).trans (Nat.le_add_right _ _)
    refine ⟨add_old w z z p _ b _ feeds feeds slots,?_⟩
    have result:=add_value w z z p (reg w d n+4) 0 0 b (decide (i=0)) feeds feeds slots natural natural
    change view (rows 0 b (addRows ..)) p w=_
    rw [result];by_cases at0:i=0
    · simpa only [digits,at0,if_true,decide_true,Nat.cast_one,BitStream.digit,Nat.zero_add] using (encode_cast w 1).symm
    · simpa only [digits,if_neg at0,decide_eq_false at0,Nat.cast_zero,BitStream.digit,Bool.false_eq_true,if_false,Nat.zero_add] using (encode_cast w 0).symm
  obtain ⟨saved,val⟩:=PermissionWordOutputs.scan w d n first_ stages (digits w) one
  dsimp only;simp only [full,rows_append]
  exact ⟨fun j hj=>(saved j (by omega)).trans (old j hj),val⟩

def regT (w a i:Term h):Term h:=a.plus (w.times i)
def pieceT (w n z d i:Term h):Family h:=
  let p:=regT w d i;let s:=(regT w d n).plus (.constant 4)
  .branch i (.constant 0) (addTemplate w z z p s true) (addTemplate w z z p s false)
def fullT (w n z d:Term h):Family h:=
  .seq (zeroTemplate w z) (.each n (pieceT w.up n.up z.up d.up (.var (Fin.last h))))
theorem printed_piece (w n z d i:Term h) (v:Fin h→ℕ):(pieceT w n z d i).rows v=
    piece (w.eval v) (n.eval v) (z.eval v) (d.eval v) (i.eval v):=by
  simp only [pieceT,piece,Family.rows,regT,reg,add_template,Term.times_value,Term.plus,Term.eval,Bin.eval]
  split_ifs <;> simp_all
theorem printed (w n z d:Term h) (v:Fin h→ℕ):(fullT w n z d).rows v=full (w.eval v) (n.eval v) (z.eval v) (d.eval v):=by
  simp only [fullT,Family.rows,zero_template,printed_piece,Term.lifted,Term.eval,extend,Fin.lastCases_last,full]

#print axioms effect
#print axioms printed
end Paper7.PermissionJetSeedFile
