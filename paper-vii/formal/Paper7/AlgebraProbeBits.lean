import Paper7.AlgebraMenuGeometry
import Paper7.AlgebraWordReduction

/-! Actual high-bit reconstruction and the one-count witness for a
complete numerical Appendix D probe coordinate. The public query
addresses do not depend on any answers. -/

namespace Paper7.ProbeBits

open NativePackets Finset
open scoped Classical BigOperators

abbrev W (p:ℕ):=FinitePrecision.Word p

abbrev High (p h:ℕ) := {j:Fin p // h≤j.val}

def read (u:W p) (h:ℕ) (j:High p h) := u.val.testBit j.val.val

def accumulate (v:ℕ→Bool) : ℕ→ℕ
  | 0=>0
  | n+1=>accumulate v n+2^n*(v n).toNat

theorem accumulated (v:ℕ) (n:ℕ) : accumulate v.testBit n=v%2^n := by
  induction n with
  | zero=>simp [accumulate,Nat.mod_one]
  | succ n ih=>
    rw [accumulate,ih,Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
    have hh:=Nat.mod_lt (v/2^n) (by decide:0<2)
    by_cases x:v/2^n%2=1
    · simp [x]
    · have eq:v/2^n%2=0:=by omega
      simp [eq]

theorem low_zero (u:W p) (h:ℕ) (fit:h≤p) (power:(2:W p)^h∣u) {j:ℕ} (hj:j<h) :
    u.val.testBit j=false := by
  let φ:W p→+*W h:=ZMod.castHom (pow_dvd_pow 2 fit) _
  have hq:(2:W h)^h=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^h)
  have z:φ u=0:=zero_dvd_iff.mp (hq ▸ (by simpa only [map_pow,map_ofNat] using map_dvd φ power : (2:W h)^h∣φ u))
  have zz: (u.val:W h)=0:=by
    have:=congrArg φ (ZMod.natCast_zmod_val u)
    rw [map_natCast,z] at this;exact this
  have md : u.val%2^h=0 := by
    have hh:=congrArg (fun v:W h=>v.val) zz
    change ZMod.val ((u.val:ℕ):W h)=ZMod.val (0:W h) at hh
    rw [ZMod.val_natCast,ZMod.val_zero] at hh;exact hh
  have hn:=congrArg (fun v:ℕ=>v.testBit j) md
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.zero_testBit] using hn

def decode (p h:ℕ) (answer:High p h→Bool) : W p :=
  (accumulate (fun j=>if hj:h≤j ∧ j<p then answer ⟨⟨j,hj.2⟩,hj.1⟩ else false) p:ℕ)

theorem decoded (u:W p) (h:ℕ) (fit:h≤p) (pw:(2:W p)^h∣u) : decode p h (read u h)=u := by
  let f:=fun j=>if hj:h≤j ∧ j<p then read u h ⟨⟨j,hj.2⟩,hj.1⟩ else false
  have all:f=u.val.testBit:=by
    funext j
    by_cases ah:h≤j ∧ j<p
    · simp [f,ah,read]
    · rw [show f j=false by simp [f,ah]]
      symm
      by_cases jh:j<h
      · exact low_zero u h fit pw jh
      · exact Nat.testBit_lt_two_pow (u.val_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  change (accumulate f p:W p)=_
  rw [all,accumulated,Nat.mod_eq_of_lt u.val_lt,ZMod.natCast_zmod_val]

noncomputable def coord {A I:Type} [CommRing A] [Algebra TruncatedProbeMenu.Base A] [Fintype I]
    (b:Module.Basis I TruncatedProbeMenu.Base A) (p:ℕ) (i:I) : NativeWords.Word A p→+W p where
  toFun q:=TruncatedProbeMenu.reduce p (b.repr (NativeWords.sectionOf p q) i)
  map_zero':=by
    have h:NativeWords.reduce A p (NativeWords.sectionOf p 0)=NativeWords.reduce A p 0:=by rw [NativeWords.section_spec,map_zero]
    simpa using (NativeWords.coordinates b _ _ _).mp h i
  map_add' x y:=by
    have h:NativeWords.reduce A p (NativeWords.sectionOf p (x+y))=NativeWords.reduce A p (NativeWords.sectionOf p x+NativeWords.sectionOf p y):=by
      rw [map_add,NativeWords.section_spec,NativeWords.section_spec,NativeWords.section_spec]
    simpa using (NativeWords.coordinates b _ _ _).mp h i

theorem coord_power {C:Type} [CommRing C] (φ:C→+W p) {x:C} (dv:(2:C)^h∣x) : (2:W p)^h∣φ x := by
  obtain ⟨y,rfl⟩:=dv;refine ⟨φ y,?_⟩
  simpa only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using φ.map_nsmul y (2^h)

variable {I:Type} [Fintype I]

/-- The last guessed p-bit number is compared directly with the
least representative of the witness weight. -/
abbrev Accept (f:I→W p) := {z:I×Fin (2^p) // z.2.val<(f z.1).val}

def accepted (f:I→W p) : Accept f ≃ ((i:I) × Fin (f i).val) where
  toFun z:=⟨z.val.1,⟨z.val.2.val,z.property⟩⟩
  invFun z:=⟨(z.1,⟨z.2.val,z.2.isLt.trans (f z.1).val_lt⟩),z.2.isLt⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem single_count (f:I→W p) : (Fintype.card (Accept f):W p)=∑i,f i := by
  rw [Fintype.card_congr (accepted f),Fintype.card_sigma]
  simp [Nat.cast_sum]

variable {a B:ℕ} {R:Type} [CommRing R] (G:Layout a B) (φ:R→+W p)
  (A:Y G→R) (D:Xbits G→R) (K:MatrixEntry G R)

noncomputable def witness (q:Xbits G×Y G) : W p :=
  φ (A q.2*D q.1*∏k,∏i,if q.2 k i then form G K k (q.1 k) i else 1-form G K k (q.1 k) i)

theorem complete_count :
    (Fintype.card (Accept (witness G φ A D K)):W p)=φ (deformation G A D K) := by
  rw [single_count,Fintype.sum_prod_type,deformation,map_sum];simp only [map_sum,witness]

theorem actual_probe {N:NativeNetwork.Net R} (F:NativeNetwork.Packing N a B)
    (t:W (a+1)) (z:R) (j:ℕ) :
    (φ (deformation F.P (NativeNetwork.leftValue F) (NativeNetwork.rightValue F) (weights F.P t z))).val.testBit j=
      ((Fintype.card (Accept (witness F.P φ (NativeNetwork.leftValue F) (NativeNetwork.rightValue F) (weights F.P t z))))%2^p).testBit j := by
  rw [←complete_count];simp [ZMod.val_natCast]

#print axioms decoded
#print axioms coord
#print axioms coord_power
#print axioms single_count
#print axioms actual_probe

end Paper7.ProbeBits
