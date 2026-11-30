import Paper7.FinitePrecisionCountOracle
import Mathlib.Data.Nat.Size

/-! Fixed-length, uniquely decodable bit strings for the local
nondeterministic choices, including an explicit invalid-code test.
Only a single row summand is selected at each physical row. -/

namespace Paper7.PacketCount

open FinitePrecision NativePackets NativeTiles ModeLabels SelectedRows FiniteThreshold Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)

def bits (d n:ℕ):ℕ:=d+1+n.size+1

def label {p:Fin B} {g:Fin groups} : Option (Target s p g d n)→ℕ
  | none=>0
  | some v=>1+v.1.val.val*n+v.2.val

def parse (p:Fin B) (g:Fin groups) (x:ℕ) : Option (Option (Target s p g d n)) :=
  if x=0 then some none else
    let r:=(x-1)/n
    let j:=(x-1)%n
    if hr:r<2^(d+1) then if hj:j<n then
      if h:Crossing s p g (⟨r,hr⟩:Tile d) then some (some (⟨⟨r,hr⟩,h⟩,⟨j,hj⟩)) else none
      else none else none

theorem label_lt {p:Fin B} {g:Fin groups} (v:Option (Target s p g d n)) : label s v<2^(bits d n) := by
  cases v with
  | none=>exact Nat.two_pow_pos _
  | some v=>
    have lt:v.1.val.val*n+v.2.val<2^(d+1)*n := by
      have u:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt v.1.val.isLt)
      have b:=v.2.isLt;rw [Nat.succ_mul] at u;omega
    have nle:n<2^n.size:=Nat.size_le.mp le_rfl
    have bound:=Nat.mul_le_mul_left (2^(d+1)) nle.le
    rw [bits,pow_add,pow_add,pow_one]
    change 1+v.1.val.val*n+v.2.val<_
    have hpos:0<2^(d+1)*2^n.size:=by positivity
    omega

theorem parse_label {p:Fin B} {g:Fin groups} (v:Option (Target s p g d n)) :
    parse s p g (label s v)=some v := by
  cases v with
  | none=>simp [parse,label]
  | some v=>
    have pn:0<n:=by have:=v.2.isLt;omega
    have dv: (v.1.val.val*n+v.2.val)/n=v.1.val.val := by
      rw [Nat.mul_comm v.1.val.val n,Nat.mul_add_div pn,Nat.div_eq_of_lt v.2.isLt,Nat.add_zero]
    have md:(v.1.val.val*n+v.2.val)%n=v.2.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt v.2.isLt]
    have pos:1+v.1.val.val*n+v.2.val≠0:=by omega
    simp only [label,parse,if_neg pos,show 1+v.1.val.val*n+v.2.val-1=v.1.val.val*n+v.2.val by omega,
      dv,md,dif_pos v.1.val.isLt,dif_pos v.2.isLt,dif_pos v.1.property]

theorem label_parse {p:Fin B} {g:Fin groups} {x:ℕ} {v:Option (Target s p g d n)}
    (h:parse s p g x=some v) : label s v=x := by
  unfold parse at h
  split at h
  next z=>subst x;cases h;rfl
  next nz=>
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    change 1+(x-1)/n*n+(x-1)%n=x
    have e:=Nat.mod_add_div (x-1) n
    rw [Nat.mul_comm n] at e
    omega

def Raw (p:Fin B) (g:Fin groups) (n:ℕ) := Fin (L.rows p g)→Fin (bits d n)→Bool

noncomputable instance (p:Fin B) (g:Fin groups) (n:ℕ) : Fintype (Raw L p g n) :=
  inferInstanceAs (Fintype (Fin (L.rows p g)→Fin (bits d n)→Bool))

def encodeChoices {p:Fin B} {g:Fin groups} (v:Picks (n:=n) L s p g) : Raw L p g n :=
  fun i=>digits (bits d n) (label s (v i))

def readChoices {p:Fin B} {g:Fin groups} (x:Raw L p g n) : Picks (n:=n) L s p g :=
  fun i=>(parse s p g (number (x i))).getD none

def Valid {p:Fin B} {g:Fin groups} (x:Raw L p g n) := ∀i,(parse (d:=d) (n:=n) s p g (number (x i))).isSome

theorem read_write {p:Fin B} {g:Fin groups} (v:Picks (n:=n) L s p g) : readChoices L s (encodeChoices L s v)=v := by
  funext i;simp only [readChoices,encodeChoices,number_digits _ _ (label_lt s _),parse_label,Option.getD_some]

theorem encoding_valid {p:Fin B} {g:Fin groups} (v:Picks (n:=n) L s p g) : Valid L s (encodeChoices L s v) := by
  intro i;simp only [encodeChoices,number_digits _ _ (label_lt s _),parse_label,Option.isSome_some]

theorem write_read {p:Fin B} {g:Fin groups} (x:Raw L p g n) (hx:Valid L s x) :
    encodeChoices L s (readChoices L s x)=x := by
  funext i
  have hv:=hx i
  cases eq:parse (n:=n) (d:=d) s p g (number (x i)) with
  | none=>rw [eq] at hv;contradiction
  | some v=>
    change digits (bits d n) (label s ((parse s p g (number (x i))).getD none))=x i
    simp only [eq,Option.getD_some,label_parse s eq]
    exact number_injective _ (number_digits _ _ (number_lt _))

def rawEquiv (p:Fin B) (g:Fin groups) (n:ℕ) : Picks (n:=n) L s p g ≃ {x:Raw L p g n // Valid L s x} where
  toFun v:=⟨encodeChoices L s v,encoding_valid L s v⟩
  invFun x:=readChoices L s x.val
  left_inv:=read_write L s
  right_inv x:=Subtype.ext (write_read L s x.val x.property)

#print axioms rawEquiv

end Paper7.PacketCount
