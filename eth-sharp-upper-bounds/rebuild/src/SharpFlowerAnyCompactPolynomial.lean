import SharpFlowerNormalizePolynomial

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

namespace AnyCompact

private theorem norm_boot :
    Prints (fun x : NormInput=>records x.rows) (fun x=>x.live 0) := by
  let s := fun x : NormInput=>records x.rows
  have d := copy s
  apply (d.both (d.both ((constant s (tally 0)).both (constant s [])))).congr
  intro x
  rfl

private theorem norm_output :
    Prints (fun x : NormInput=>pair (x.live x.rows.length) (records x.rows))
      (fun x=>records (x.acc x.rows.length)) := by
  have p : Prints (fun x : NormInput=>pair (x.live x.rows.length) (records x.rows))
    (fun x=>x.live x.rows.length) := fst_ _ _
  exact p.second.second.second

private theorem marker_ : Prints src (fun x=>x.raw.isEmpty::x.src) := by
  have bit : Prints src (fun x=>[x.raw.isEmpty]) := by
    apply ((copy src).ifEmpty (constant src [true]) (constant src [false])).congr
    intro x
    unfold src
    cases x.raw with
    | nil=>rfl
    | cons A As=>
      change (if (Fields.unary (bits A).length ++ (bits A ++ records As)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  exact bit.append (copy src)

/-- Uniform polynomial bound on physical normalization, including the
actually executed empty-input branch and framing/unframing of record files. -/
theorem actual_poly :
    ∃ Z : Routine, ∃ C c A a K e L l F f J j P p M m : ℕ, ∀ x : AnyCompact,
      let S:=x.src.length+1
      let B:=16*S
      let inner:=72*(B+1)+28*(A*(B+2)^a)+64
      let cost:=C*(2*B+2)^c+K*(2*B+1)^e+(S+1)*inner
      let price:=72*(B+1)+28*cost+64
      let fixed:=L*(2*B+1)^l
      let all_:=P*S^p+1+M*S^m+F*(S+B)^f+fixed+S*price+J*S^j
      ∃ t≤all_, ∃ R≤all_, Z.takes x.src x.out t R := by
  obtain ⟨D,d,C,c,A,a,K,e,L,l,norm⟩ := actual_normalize_poly
  obtain ⟨E,g,F,f,prepare⟩ := callback norm_boot norm_output D d
  obtain ⟨I,i,J,j,empty⟩ := (constant src []).returns
  let no : Routine := ⟨I,i⟩
  let yes : Routine := ⟨E,g⟩
  obtain ⟨R,M,m,route⟩ := marked yes no
  obtain ⟨Z,z,P,p,boot⟩ := forward marker_ R.device R.out
  refine ⟨⟨Z,z⟩,C,c,A,a,K,e,L,l,F,f,J,j,P,p,M,m,?_⟩
  intro x
  let S:=x.src.length+1
  let B:=16*S
  let inner:=72*(B+1)+28*(A*(B+2)^a)+64
  let cost:=C*(2*B+2)^c+K*(2*B+1)^e+(S+1)*inner
  let price:=72*(B+1)+28*cost+64
  let fixed:=L*(2*B+1)^l
  let branch:=F*(S+B)^f+fixed+S*price+J*S^j
  have select_ : ∃ t≤branch, ∃ W≤branch,
      (if x.raw.isEmpty then no else yes).takes x.src x.out t W := by
    by_cases h:x.raw=[]
    · rw [if_pos (show x.raw.isEmpty=true by simp [h])]
      obtain ⟨t,ht,ret⟩ := empty x
      change t≤J*S^j at ht
      exact ⟨t,by unfold branch;omega,t,by unfold branch;omega,
        by simpa only [Routine.takes,AnyCompact.out,normal,dif_pos h,records] using ret⟩
    · rw [if_neg (fun a=>h (List.isEmpty_iff.mp a))]
      let y := x.atoms h
      have yB : y.bound=B := rfl
      have n₀ : y.rows.length≤S := by
        have h' : y.rows.length≤(records y.rows).length := by
          rw [records_len]
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left y.rows.length (show 1≤2*y.n+1 by omega)
        change y.rows.length≤(records y.rows).length+1
        omega
      let sCost := C*(2*B+2)^c+K*(2*B+1)^e+(y.rows.length+1)*inner
      let sPrice := 72*(B+1)+28*sCost+64
      have hi : (y.rows.length+1)*inner≤(S+1)*inner :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right n₀ _)
      have lp : sPrice≤price := by unfold sPrice price sCost cost;omega
      have tp : y.rows.length*sPrice≤S*price := Nat.mul_le_mul n₀ lp
      have nonzero : 1≤S := by unfold S;omega
      have qp : price≤S*price := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right price nonzero
      let framing:=F*((records y.rows).length+(y.live y.rows.length).length+1)^f
      have fp : framing≤F*(S+B)^f := by
        have w := y.live_bound y.rows.length le_rfl
        rw [yB] at w
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have e : (records y.rows).length+1=S := rfl;omega) _)
      obtain ⟨t,ht,W,hW,ret⟩ := norm y
      obtain ⟨v,hv,out⟩ := prepare y t W ret
      change t≤fixed+y.rows.length*sPrice at ht
      change W≤fixed+sPrice at hW
      change v≤framing+t at hv
      refine ⟨v,?_,framing+W,?_,?_⟩
      · unfold branch
        omega
      · unfold branch
        omega
      · simpa only [Routine.takes,AnyCompact.out,normal,dif_neg h] using out
  obtain ⟨t,ht,W,hW,ret⟩ := select_
  obtain ⟨v,hv,ans⟩ := route x.raw.isEmpty x.src x.out t W ret
  obtain ⟨u,hu,res⟩ := boot x (Fields.word x.out) v _ ans
  change v≤M*S^m+t at hv
  change u≤P*S^p+1+v at hu
  refine ⟨u,?_,max (P*S^p) (M*S^m+W),?_,res⟩
  · change u≤P*S^p+1+M*S^m+F*(S+B)^f+fixed+S*price+J*S^j
    unfold branch at ht
    omega
  · change max (P*S^p) (M*S^m+W)≤P*S^p+1+M*S^m+F*(S+B)^f+fixed+S*price+J*S^j
    unfold branch at hW
    exact max_le (by omega) (by omega)

#print axioms actual_poly
end AnyCompact
end ETHSharpOuter.SparseDfs.Flower
