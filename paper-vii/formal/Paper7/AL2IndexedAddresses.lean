import Paper7.AL2IndexedTableSource

/-! Indexing all pairs of demanded operands, with the unneeded input
of a unary gate represented by the unique width-zero residue. The
zero-extension descriptor uses just the shorter demanded width. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files NativeBinary
open FinitePrecision (Word narrow)

def spec (op:Op) (h:ℕ):Spec:=
  ⟨opcode op,h,match op with | .extend p _=>min h p | _=>extra op⟩

theorem spec_widths (op:Op) (h:ℕ):
    ((spec op h).xw,(spec op h).yw)=op.inputs h:=by
  cases op with
  | ring w o=>cases o <;> rfl
  | inverse | shift | division=>rfl
  | extend p w=>simp [spec,Spec.xw,Spec.yw,arity,opcode,Op.inputs]

def address (p:Spec) (x y:ℕ):ℕ:=trim p.xw x+2^p.xw*trim p.yw y

theorem address_lt (p:Spec) (x y:ℕ):address p x y<2^p.width:=by
  have lo:trim p.xw x<2^p.xw:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have hi:trim p.yw y<2^p.yw:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have bound:=Nat.mul_le_mul_left (2^p.xw) hi
  rw [Nat.mul_succ] at bound
  rw [address,Spec.width,pow_add];omega

theorem data_address (p:Spec) (x y:ℕ):
    p.data (address p x y)=⟨p.h,p.a,trim p.xw x,trim p.yw y⟩:=by
  dsimp only [Spec.data,address]
  have lo:trim p.xw x<2^p.xw:=Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt lo,Nat.zero_add]

private theorem odd_trim (h x:ℕ):oddOK h (trim h x)=oddOK h x:=by
  by_cases empty:h=0
  · simp [oddOK,empty]
  · simp only [oddOK,empty,false_or,Nat.odd_iff,trim,Nat.mod_mod_of_dvd _ (dvd_pow_self 2 empty)]

private theorem div_trim (a h x:ℕ):(2^a∣trim (a+h) x)↔2^a∣x:=by
  simp only [Nat.dvd_iff_mod_eq_zero,trim,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right a h))]

theorem indexed_good (op:Op) (h x y:ℕ):
    let p:=spec op h
    good p.k (p.data (address p x y))=good (opcode op) ⟨h,extra op,x,y⟩:=by
  dsimp only;rw [data_address]
  cases op with
  | ring w o=>cases o <;> rfl
  | extend=>rfl
  | inverse w=>exact odd_trim h x
  | shift a w=>exact Bool.eq_iff_iff.mpr (by simp only [spec,opcode,extra,good,Spec.xw,arity,decide_eq_true_eq,div_trim])
  | division a w=>
    change (decide (2^a∣trim (a+h) x) && decide (2^a∣trim (a+h) y) && oddOK h (trim (a+h) y/2^a))=_
    simp only [div_trim]
    rw [trim,pow_add,Nat.mod_mul_right_div_self,←show trim h (y/2^a)=(y/2^a)%2^h from rfl,odd_trim]
    rfl

theorem indexed_value (op:Op) (h x y:ℕ):
    let p:=spec op h
    value p.k (p.data (address p x y))=op.table h x y:=by
  dsimp only
  let p:=spec op h;let z:=address p x y
  have ax:z%2^p.xw=trim p.xw x:=congrArg Data.x (data_address p x y)
  have ay:z/2^p.xw=trim p.yw y:=congrArg Data.y (data_address p x y)
  change value p.k ⟨h,p.a,z%2^p.xw,z/2^p.xw⟩=_
  rw [ax,ay]
  have val_:=value_table op h (trim (op.inputs h).1 x) (trim (op.inputs h).2 y)
  rw [op.table_trim] at val_
  have dims:=spec_widths op h
  have left:=congrArg Prod.fst dims;have right:=congrArg Prod.snd dims
  dsimp only at left right
  change value (spec op h).k ⟨h,(spec op h).a,trim (spec op h).xw x,trim (spec op h).yw y⟩=_
  rw [left,right]
  apply Eq.trans _ val_
  cases op with
  | ring w o=>cases o <;> rfl
  | inverse | division | shift=>rfl
  | extend low w=>simp only [spec,opcode,extra,value,min_eq_right (min_le_left h low)]

theorem word_legal (op:Op) {h:ℕ} (le_:h≤op.width) (x y:ℕ) (ok:op.legal x y):
    let p:=spec op h
    p.word (address p x y)=true::encode h (narrow le_ (op.table op.width x y)):=by
  dsimp only
  rw [Spec.word,indexed_good,legal_entry op le_ x y ok,if_pos rfl,indexed_value,op.adequate le_ x y ok,op.table_trim]
  rfl

end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.indexed_good
#print axioms Paper7.EffectivePrecision.Indexed.word_legal
