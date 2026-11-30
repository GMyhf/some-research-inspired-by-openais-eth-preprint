import Paper7.FinitePrecisionGraphRename
import Paper7.FinitePrecisionExposingWindow

/-! Associating the two real disjoint unary extensions, with their
original signs, to the carrier indices of the exposing packing. The
isomorphism fixes the initial tensor graph pointwise. -/

namespace Paper7.NativeRename

open NativeNetwork SourceHost MarkerHost
attribute [local instance] Classical.propDecidable

variable {U A B X:Type} (f:U≃A⊕B)

def spread : (A⊕B)×Bool ≃ (A×Bool)⊕(B×Bool) where
  toFun z:=match z with | (.inl a,s)=>.inl (a,s) | (.inr b,s)=>.inr (b,s)
  invFun z:=match z with | .inl (a,s)=>(.inl a,s) | .inr (b,s)=>(.inr b,s)
  left_inv z:=by rcases z with ⟨a|b,s⟩ <;> rfl
  right_inv z:=by cases z <;> rfl

def endpoints (X:Type) : (X⊕U×Bool) ≃ (X⊕A×Bool)⊕B×Bool :=
  (Equiv.sumCongr (Equiv.refl X) ((Equiv.prodCongr f (Equiv.refl _)).trans spread)).trans
    (Equiv.sumAssoc _ _ _).symm

def names (X:Type) : (X⊕U) ≃ (X⊕A)⊕B :=
  (Equiv.sumCongr (Equiv.refl X) f).trans (Equiv.sumAssoc _ _ _).symm

@[simp] theorem endpoints_old (x:X) : endpoints f X (.inl x)=.inl (.inl x) := rfl
@[simp] theorem names_old (x:X) : names f X (.inl x)=.inl (.inl x) := rfl
@[simp] theorem ends_left (x:A) (s:Bool) : endpoints f X (.inr (f.symm (.inl x),s))=.inl (.inr (x,s)) := by
  change (Equiv.sumAssoc _ _ _).symm (.inr (spread (f (f.symm (.inl x)),s)))=_;rw [Equiv.apply_symm_apply];rfl
@[simp] theorem ends_right (x:B) (s:Bool) : endpoints f X (.inr (f.symm (.inr x),s))=.inr (x,s) := by
  change (Equiv.sumAssoc _ _ _).symm (.inr (spread (f (f.symm (.inr x)),s)))=_;rw [Equiv.apply_symm_apply];rfl
@[simp] theorem names_left (x:A) : names f X (.inr (f.symm (.inl x)))=.inl (.inr x) := by
  change (Equiv.sumAssoc _ _ _).symm (.inr (f (f.symm (.inl x))))=_;rw [Equiv.apply_symm_apply];rfl
@[simp] theorem names_right (x:B) : names f X (.inr (f.symm (.inr x)))=.inr x := by
  change (Equiv.sumAssoc _ _ _).symm (.inr (f (f.symm (.inr x))))=_;rw [Equiv.apply_symm_apply];rfl

def transportedSign (pol:B→Bool) (u:U) : Bool := (f u).elim (fun _=>true) pol

variable {R:Type} [CommRing R] [Fintype U] [Fintype A] [Fintype B] (N:Net R) (pol:B→Bool)

noncomputable def sameSigns : Iso (disjoint N (signed R (transportedSign f pol)))
    (disjoint (disjoint N (forced R A)) (signed R pol)) where
  edges:=endpoints f N.E
  rows:=endpoints f N.V
  cols:=names f N.W
  left z:=by
    rcases z with z|⟨u,s⟩;rfl
    change _=endpoints f N.V (.inr (u,s))
    obtain ⟨w,rfl⟩:=f.symm.surjective u
    rcases w with a|b
    · erw [ends_left (X:=N.E) f a s,ends_left (X:=N.V) f a s];rfl
    · erw [ends_right (X:=N.E) f b s,ends_right (X:=N.V) f b s];rfl
  right z:=by
    rcases z with z|⟨u,s⟩;rfl
    change _=names f N.W (.inr u)
    obtain ⟨w,rfl⟩:=f.symm.surjective u
    rcases w with a|b
    · erw [ends_left (X:=N.E) f a s,names_left (X:=N.W) f a];rfl
    · erw [ends_right (X:=N.E) f b s,names_right (X:=N.W) f b];rfl
  rowEval v x:=by
    rcases v with v|⟨u,s⟩;rfl
    obtain ⟨w,rfl⟩:=f.symm.surjective u
    rcases w with a|b
    · erw [ends_left (X:=N.V) f a s];change (if s then if x (.inl (.inr (a,s))) then 1 else 0 else 1)=
        (if s then if x (endpoints f N.E (.inr (f.symm (.inl a),s)))=transportedSign f pol (f.symm (.inl a)) then 1 else 0 else 1)
      simp [transportedSign,ends_left (X:=N.E) f]
    · erw [ends_right (X:=N.V) f b s];change (if s then if x (.inr (b,s))=pol b then 1 else 0 else 1)=
        (if s then if x (endpoints f N.E (.inr (f.symm (.inr b),s)))=transportedSign f pol (f.symm (.inr b)) then 1 else 0 else 1)
      simp [transportedSign,ends_right (X:=N.E) f]
  colEval v x:=by
    rcases v with v|u;rfl
    obtain ⟨w,rfl⟩:=f.symm.surjective u
    rcases w with a|b
    · erw [names_left (X:=N.W) f a];change (if x (.inl (.inr (a,false)))=x (.inl (.inr (a,true))) then 1 else 0)=
        (if x (endpoints f N.E (.inr (f.symm (.inl a),false)))=x (endpoints f N.E (.inr (f.symm (.inl a),true))) then 1 else 0)
      simp only [ends_left (X:=N.E) f]
    · erw [names_right (X:=N.W) f b];change (if x (.inr (b,false))=x (.inr (b,true)) then 1 else 0)=
        (if x (endpoints f N.E (.inr (f.symm (.inr b),false)))=x (endpoints f N.E (.inr (f.symm (.inr b),true))) then 1 else 0)
      simp only [ends_right (X:=N.E) f]

#print axioms sameSigns

end Paper7.NativeRename
