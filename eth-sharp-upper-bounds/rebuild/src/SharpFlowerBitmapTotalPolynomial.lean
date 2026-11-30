import SharpFlowerBitmapPolynomial
import SharpFlowerBitmapAll

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace AnyBitmap

private theorem flag_ (k : ℕ) : Prints (input (k:=k)) tagged_ := by
  let s := input (k:=k)
  have raw : Prints s (fun x=>records x.rows) := snd_ _ _
  have flag : Prints s (fun x=>[x.rows.isEmpty]) := by
    apply (raw.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    cases x.rows with
    | nil=>rfl
    | cons C tail =>
      change (if (Fields.unary (bits C).length ++ (bits C ++ records tail)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  exact flag.append (copy s)

/-- Explicit bounded full bitmap print from any compact source image,
including the physically separate all-zero writer for empty formulas. -/
theorem total_poly (k : ℕ) :
    ∃ Z : Routine, ∃ A a K e C c P p L l J u B b F f M m : ℕ, ∀ x : AnyBitmap k,
      let S:=x.input.length+1
      let Q:=S^k
      let R:=16*(Q+2*S+1)
      let inner:=72*(R+1)+28*(A*(R+2)^a)+64
      let lane:=C*(2*R+1)^c+K*(2*R+1)^e+(S+1)*inner
      let one:=P*(R+3)^p+lane
      let price:=72*(R+1)+28*one+64
      let fixed:=L*(2*R+1)^l
      let post:=J*(2*R+1)^u
      let cap:=B*S^b+1+F*S^f+post+fixed+Q*price+M*S^m
      ∃ t≤cap, ∃ W≤cap, Z.takes x.input x.vector t W := by
  obtain ⟨D,d,A,a,K,e,C,c,P,p,L,l,J,u,write⟩ := actual_bitmap_poly k
  obtain ⟨U,uC,M,m,zero_⟩ := (actual_zero_vector k).returns
  let yes : Routine := ⟨D,d⟩
  let no : Routine := ⟨U,uC⟩
  obtain ⟨E,F,f,choose_⟩ := marked yes no
  obtain ⟨Z,o,B,b,boot⟩ := forward (flag_ k) E.device E.out
  refine ⟨⟨Z,o⟩,A,a,K,e,C,c,P,p,L,l,J,u,B,b,F,f,M,m,?_⟩
  intro x
  let S:=x.input.length+1
  let Q:=S^k
  let R:=16*(Q+2*S+1)
  let inner:=72*(R+1)+28*(A*(R+2)^a)+64
  let lane:=C*(2*R+1)^c+K*(2*R+1)^e+(S+1)*inner
  let one:=P*(R+3)^p+lane
  let price:=72*(R+1)+28*one+64
  let fixed:=L*(2*R+1)^l
  let post:=J*(2*R+1)^u
  let branch:=post+fixed+Q*price+M*S^m
  have cost : ∃ t≤branch, ∃ W≤branch,
      (if x.rows.isEmpty then no else yes).takes x.input x.vector t W := by
    by_cases last : x.rows=[]
    · rw [if_pos (show x.rows.isEmpty=true by simp [last])]
      obtain ⟨t,ht,ok⟩:=zero_ ⟨x,last⟩
      change t≤M*S^m at ht
      exact ⟨t,by unfold branch;omega,t,by unfold branch;omega,ok⟩
    · rw [if_neg (fun h=>last (List.isEmpty_iff.mp h))]
      let y : BitmapInput k :=
        ⟨x.slots,x.rows,Nat.pos_of_ne_zero (fun h=>last (List.length_eq_zero_iff.mp h))⟩
      let r:=y.bound
      let it:=72*(r+1)+28*(A*(r+2)^a)+64
      let la:=C*(2*r+1)^c+K*(2*r+1)^e+(y.rows.length+1)*it
      let on:=P*(r+3)^p+la
      let pr:=72*(r+1)+28*on+64
      have source_len : S=2*x.slots+(records x.rows).length+2 := by
        unfold S input
        rw [pair_length]
        simp only [tally,List.length_replicate]
      have slots : x.slots+1≤S := by omega
      have compactRows : (records x.rows).length≤S := by omega
      have np : y.rows.length≤S := by
        have z : x.rows.length≤(records x.rows).length := by
          rw [records_len]
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.rows.length (show 1≤2*x.slots+1 by omega)
        exact z.trans compactRows
      have cp : y.cap≤Q := Nat.pow_le_pow_left slots k
      have rB : r≤R := by
        change 16*(y.cap+x.slots+(records x.rows).length+1)≤16*(Q+2*S+1)
        omega
      have ir : it≤ inner := by
        have h:= Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right rB 2) a)
        unfold it inner
        omega
      have lr : la≤lane := by
        have c0 : 2*r+1≤2*R+1 := by omega
        have a0 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left c0 c)
        have a1 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left c0 e)
        have a2 := Nat.mul_le_mul (Nat.add_le_add_right np 1) ir
        unfold la lane
        omega
      have pR : pr≤price := by
        have a0 := Nat.mul_le_mul_left P (Nat.pow_le_pow_left (Nat.add_le_add_right rB 3) p)
        unfold pr price on one
        omega
      have fR : L*(2*r+1)^l≤fixed := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have jR : J*(2*r+1)^u≤post := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have tot : y.cap*pr≤Q*price := Nat.mul_le_mul cp pR
      have qn : 0<Q := by unfold Q; exact Nat.pow_pos (by omega)
      have full : price≤Q*price := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right price qn
      obtain ⟨t,ht,W,hW,out⟩ := write y
      change t≤J*(2*r+1)^u+L*(2*r+1)^l+y.cap*pr at ht
      change W≤J*(2*r+1)^u+L*(2*r+1)^l+pr at hW
      exact ⟨t,by unfold branch;omega,W,by unfold branch;omega,out⟩
  obtain ⟨t,ht,W,hW,cert⟩ := cost
  obtain ⟨v,hv,got⟩ := choose_ x.rows.isEmpty x.input x.vector t W cert
  obtain ⟨r,hr,ret⟩ := boot x (Fields.word x.vector) v _ got
  change v≤F*S^f+t at hv
  change r≤B*S^b+1+v at hr
  refine ⟨r,?_,max (B*S^b) (F*S^f+W),?_,ret⟩
  · change r≤B*S^b+1+F*S^f+post+fixed+Q*price+M*S^m
    unfold branch at ht
    omega
  · change max (B*S^b) (F*S^f+W)≤B*S^b+1+F*S^f+post+fixed+Q*price+M*S^m
    unfold branch at hW
    exact max_le (by omega) (by omega)

#print axioms total_poly
end AnyBitmap
end ETHSharpOuter.SparseDfs.Flower
