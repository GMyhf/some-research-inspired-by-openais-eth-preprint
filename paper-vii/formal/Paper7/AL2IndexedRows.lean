import Paper7.AL2IndexedFields

/-! A table row is determined by its opcode, demanded widths and two
small binary residues. Invalid entries carry an explicit error tag. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files NativeBinary
open RegionHierarchy.Square.Arithmetic (bits)
open FinitePrecision (Word narrow)
open CircuitLanguages CircuitLanguages.Preparation

inductive Kind where
  | add | sub | mul | inverse | extend | shift | division
  deriving DecidableEq

def Kind.code : Kind→Fin 7
  | .add=>0 | .sub=>1 | .mul=>2 | .inverse=>3 | .extend=>4 | .shift=>5 | .division=>6

def opcode : Op→Kind
  | .ring _ .add=>.add | .ring _ .sub=>.sub | .ring _ .mul=>.mul
  | .inverse _=>.inverse | .extend _ _=>.extend | .shift _ _=>.shift | .division _ _=>.division

def extra : Op→ℕ
  | .extend p _=>p | .shift a _ | .division a _=>a | _=>0

structure Data where
  h : ℕ
  a : ℕ
  x : ℕ
  y : ℕ

def arity : Kind→ℕ→ℕ→ℕ×ℕ
  | .add,h,_ | .sub,h,_ | .mul,h,_ => (h,h)
  | .inverse,h,_ => (h,0)
  | .extend,h,p => (min h p,0)
  | .shift,h,a => (a+h,0)
  | .division,h,a => (a+h,a+h)

def body (k:Kind) (r:Data):Files.Word:=
  let z:=arity k r.h r.a
  pair (tally r.h) (pair (tally r.a) (pair (bits z.1 r.x) (bits z.2 r.y)))

def raw (k:Kind) (r:Data):Files.Word:=Fields.unary (k.code.val)++body k r

def good : Kind→Data→Bool
  | .inverse,r => oddOK r.h r.x
  | .shift,r => decide (2^r.a∣r.x)
  | .division,r => (decide (2^r.a∣r.x) && decide (2^r.a∣r.y)) && oddOK r.h (r.y/2^r.a)
  | _,_=>true

def value (k:Kind) (r:Data):Word r.h:=
  match k with
  | .add=>(r.x:Word r.h)+(r.y:Word r.h)
  | .sub=>(r.x:Word r.h)-(r.y:Word r.h)
  | .mul=>(r.x:Word r.h)*(r.y:Word r.h)
  | .inverse=>Ring.inverse (r.x:Word r.h)
  | .extend=>(trim (min r.h r.a) r.x:ℕ)
  | .shift=>(r.x/2^r.a:ℕ)
  | .division=>((r.x/2^r.a:ℕ):Word r.h)*Ring.inverse ((r.y/2^r.a:ℕ):Word r.h)

def output (k:Kind) (r:Data):Files.Word:=
  if good k r then true::encode r.h (value k r) else [false]

theorem widths (op:Op) (h:ℕ):arity (opcode op) h (extra op)=op.inputs h:=by
  cases op with
  | ring w o=>cases o <;> rfl
  | inverse | extend | shift | division=>rfl

theorem value_table (op:Op) (h x y:ℕ):value (opcode op) ⟨h,extra op,x,y⟩=op.table h x y:=by
  cases op with
  | ring w o=>cases o <;> rfl
  | inverse=>rfl
  | extend p w=>
    change (trim (min h p) x:Word h)=((x:Word p).val:Word h)
    rw [ZMod.val_natCast]
    by_cases le_:h≤p
    · rw [min_eq_left le_];exact (cast_trim le_rfl _).trans (cast_trim le_ _).symm
    · rw [min_eq_right (by omega)];rfl
  | shift=>exact (publicShift_nat ..).symm
  | division=>simp only [opcode,extra,value,Op.table,valuedDiv,publicShift_nat]

private theorem divisible_of_word (a w n:ℕ) (h:2^a∣(n:Word (a+w)).val):2^a∣n:=by
  rw [ZMod.val_natCast,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right a w))] at h
  exact Nat.dvd_iff_mod_eq_zero.mpr h

private theorem unit_flag {w h n:ℕ} (le_:h≤w) (u:IsUnit (n:Word w)):oddOK h n=true:=by
  apply decide_eq_true
  by_cases z:h=0
  · exact Or.inl z
  · have pos:0<w:=by omega
    have c:= (ZMod.isUnit_iff_coprime n (2^w)).mp u
    exact Or.inr (Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (dvd_pow_self 2 (by omega : w≠0)) c))

theorem legal_entry (op:Op) {h:ℕ} (le_:h≤op.width) (x y:ℕ) (ok:op.legal x y):
    good (opcode op) ⟨h,extra op,x,y⟩=true:=by
  cases op with
  | ring w o=>cases o <;> rfl
  | extend=>rfl
  | inverse w=>exact unit_flag le_ ok
  | shift a w=>exact decide_eq_true (divisible_of_word a w x ok)
  | division a w=>
    have dn:=divisible_of_word a w x ok.1
    have dd:=divisible_of_word a w y ok.2.1
    have u:=ok.2.2
    rw [publicShift_nat] at u
    exact by simpa only [opcode,extra,good,decide_eq_true dn,decide_eq_true dd,Bool.true_and] using unit_flag le_ u

theorem legal_value (op:Op) {h:ℕ} (le_:h≤op.width) (x y:ℕ) (ok:op.legal x y):
    output (opcode op) ⟨h,extra op,x,y⟩=
      true::encode h (narrow le_ (op.table op.width x y)):=by
  rw [output,legal_entry op le_ x y ok,if_pos rfl,value_table,op.adequate le_ x y ok,op.table_trim]

end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.legal_entry
#print axioms Paper7.EffectivePrecision.Indexed.legal_value
