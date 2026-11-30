import Paper7.FiniteArithmetic
import Paper7.GlobalEdgeHardPins
import Paper7.GlobalTaylorIsolation

/-! The scale-dependent rational program acts on the full independent
array. It reads each label bit by summing exactly the entries with that
bit set and multiplying by the public scalar 2⁻ʰ. -/
noncomputable section
namespace Paper7.GlobalTaylor.ScaleCircuit
open TreeDescent FiniteArithmetic GlobalEdge Finset
open scoped BigOperators Classical
variable {V:Type} [Fintype V] [DecidableEq V] {m w:ℕ}
variable (p:Fin m→Bool→V)
abbrev Space:=Raw p (2^w)
abbrev E:=Expr ℚ (Space (w:=w) p)
def row (v:V) (take:Local p (2^w) v→Bool):E (w:=w) p:=
    finiteSum (fun z:Local p (2^w) v=>if take z then .atom (.inl ⟨v,z⟩) else .atom (.inr 0))
def decode (h:ℕ) (e:Fin m) (side:Bool) (k:Fin w):E (w:=w) p:=
    .binary .mul (.atom (.inr ((2:ℚ)^h)⁻¹))
      (row p (p e side) (fun z=>(z e side rfl).val.testBit k.val))
def bitEq {I:Type} (a b:Expr ℚ I):Expr ℚ I:=
    .binary .add (.binary .add (.atom (.inr 1)) (.binary .mul (.atom (.inr (-1))) a))
      (.binary .add (.binary .mul (.atom (.inr (-1))) b) (.binary .mul (.atom (.inr 2)) (.binary .mul a b)))
def whole (h:ℕ):E (w:=w) p:=
    .binary .mul (finiteProd (fun v:V=>row p v (fun _=>true)))
      (finiteProd (fun z:Fin m×Fin w=>bitEq (decode p h z.1 false z.2) (decode p h z.1 true z.2)))
def atCorner (h:ℕ) (a:Tuples p (2^w)) (live:V→Bool) (x:Space (w:=w) p):ℚ:=
    if x.2=a x.1 ∧ live x.1 then (2:ℚ)^h else 0

omit [Fintype V] in
theorem row_value (h:ℕ) (a:Tuples p (2^w)) (live:V→Bool) (v:V) (f:Local p (2^w) v→Bool):
    exprValue (atCorner p h a live) (row p v f)=if f (a v) ∧ live v then 2^h else 0:=by
  rw [row,finiteSum_value,sum_eq_single (a v)]
  · by_cases chosen:f (a v) <;>by_cases on_:live v <;>simp [atCorner,exprValue,chosen,on_]
  · intro z _ diff;by_cases pick:f z <;>simp [exprValue,atCorner,pick,diff]
  · simp

omit [Fintype V] in
theorem decode_value (h:ℕ) (a:Tuples p (2^w)) (live:V→Bool) (e:Fin m) (side:Bool) (k:Fin w)
    (on_:live (p e side)=true):
    exprValue (atCorner p h a live) (decode p h e side k)=if ((flatten p (2^w) a e side).val.testBit k.val) then 1 else 0:=by
  simp only [decode,exprValue,operation,Sum.elim_inr,id_eq,row_value,on_,and_true,flatten];split_ifs <;>simp

theorem bit_value {I:Type} (x:I→ℚ) (a b:Expr ℚ I) (l r:Bool)
    (hl:exprValue x a=if l then 1 else 0) (hr:exprValue x b=if r then 1 else 0):
    exprValue x (bitEq a b)=if l=r then 1 else 0:=by cases l <;>cases r <;>norm_num [bitEq,exprValue,operation,hl,hr]

theorem whole_value (h:ℕ) (a:Tuples p (2^w)) (live:V→Bool):
    evaluate (whole (w:=w) p h).compile (atCorner p h a live) ()=
      if compatible p (2^w) a ∧ (∀v,live v=true) then (2:ℚ)^(h*Fintype.card V) else 0:=by
  rw [compiled_expr];simp only [whole,exprValue,operation,finiteProd_value]
  by_cases all_:∀v,live v=true
  · have total (v:V):exprValue (atCorner p h a live) (row p v (fun _=>true))=2^h:=by rw [row_value];simp [all_]
    simp_rw [total];rw [prod_const,card_univ,←pow_mul]
    have factor (z:Fin m×Fin w):
        exprValue (atCorner p h a live) (bitEq (decode p h z.1 false z.2) (decode p h z.1 true z.2))=
        if ((flatten p (2^w) a z.1 false).val.testBit z.2.val)=((flatten p (2^w) a z.1 true).val.testBit z.2.val) then 1 else 0:=
      bit_value _ _ _ _ _ (decode_value p h a live _ _ _ (all_ _)) (decode_value p h a live _ _ _ (all_ _))
    simp_rw [factor];by_cases con:compatible p (2^w) a
    · rw [if_pos ⟨con,all_⟩];have yes (z:Fin m×Fin w): (flatten p (2^w) a z.1 false).val.testBit z.2.val=(flatten p (2^w) a z.1 true).val.testBit z.2.val:=congrArg (fun y:Fin (2^w)=>y.val.testBit z.2.val) (con z.1)
      simp [yes]
    · rw [if_neg (fun e=>con e.1)];obtain ⟨e,diff⟩:=not_forall.mp con
      obtain ⟨k,no⟩:=not_forall.mp (mt (HardPins.label_eq_iff w _ _).mpr diff)
      rw [prod_eq_zero (mem_univ (e,k)) (if_neg no),mul_zero]
  · obtain ⟨v,off⟩:=not_forall.mp all_
    rw [prod_eq_zero (mem_univ v) (by rw [row_value];simp [off]),zero_mul,if_neg (fun e=>all_ e.2)]

omit [Fintype V] in
theorem row_work (v:V) (f:Local p (2^w) v→Bool):(row p v f).ops=Fintype.card (Local p (2^w) v):=by
  rw [row,finiteSum_ops];suffices (∑z:Local p (2^w) v,(if f z then (Expr.atom (.inl ⟨v,z⟩):E (w:=w) p) else .atom (.inr 0)).ops)=0 by rw [this,zero_add]
  apply sum_eq_zero;intro z _;split_ifs <;>rfl

theorem size_bound (h:ℕ):
    (whole (w:=w) p h).compile.gates≤(Fintype.card V+m*w+1)*(8*(Fintype.card (Space (w:=w) p)+2)):=by
  let N:=Fintype.card (Space (w:=w) p)
  have loc (v:V):Fintype.card (Local p (2^w) v)≤N:=
    Fintype.card_le_of_injective (fun z:Local p (2^w) v=>(⟨v,z⟩:Space p)) (fun a b e=>by simpa using e)
  have rb:(∑v:V,(row p v (fun _=>true):E (w:=w) p).ops)≤Fintype.card V*N:=by simpa only [row_work,sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun v _=>loc v)
  have cell (z:Fin m×Fin w):(bitEq (decode p h z.1 false z.2) (decode p h z.1 true z.2)).ops≤8*(N+2):=by
    simp only [bitEq,decode,Expr.ops,row_work];nlinarith only [loc (p z.1 false),loc (p z.1 true)]
  have eb:(∑z:Fin m×Fin w,(bitEq (decode p h z.1 false z.2) (decode p h z.1 true z.2)).ops)≤m*w*(8*(N+2)):=
    (sum_le_sum (s:=univ) (fun z _=>cell z)).trans (by simp)
  simp only [Expr.compile_ops,whole,Expr.ops,finiteProd_ops,Fintype.card_prod,Fintype.card_fin]
  change _≤(Fintype.card V+m*w+1)*(8*(N+2))
  have cell' (z:Fin m×Fin w):(bitEq (decode p h z.1 false z.2) (decode p h z.1 true z.2)).ops+1≤8*(N+2):=by
    simp only [bitEq,decode,Expr.ops,row_work];nlinarith only [loc (p z.1 false),loc (p z.1 true)]
  have eb':(∑z:Fin m×Fin w,(bitEq (decode p h z.1 false z.2) (decode p h z.1 true z.2)).ops)+m*w≤m*w*(8*(N+2)):=by
    simpa [sum_add_distrib] using sum_le_sum (s:=univ) (fun z _=>cell' z)
  nlinarith only [rb,eb']

theorem literal_width (h:ℕ):(((2:ℚ)^h)⁻¹).den.size=h+1:=by
  rw [show (2:ℚ)^h=((2^h:ℕ):ℚ) by norm_cast,Rat.inv_natCast_den_of_pos (by positivity),Nat.size_pow]

end Paper7.GlobalTaylor.ScaleCircuit
#print axioms Paper7.GlobalTaylor.ScaleCircuit.whole_value
#print axioms Paper7.GlobalTaylor.ScaleCircuit.size_bound
