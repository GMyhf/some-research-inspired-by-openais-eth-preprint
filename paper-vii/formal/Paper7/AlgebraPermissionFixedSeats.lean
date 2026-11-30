import Paper7.AlgebraPermissionFixedFormula
import Paper7.AlgebraPermissionUniversalInstance

/-! The fixed interpreter has one geometrical source per pair of
dimensions. Original occurrences are in file order, the two ends use
consecutive ranks, and the whole set of vacant packets is common to all
program and instance signs. -/
namespace Paper7.PermissionFixedSeats
open DefinitionalCNF CNFCloning PermissionFixedInterpreter PermissionFixedFormula SourceSeats
open PermissionUniversalSchedule
open scoped Classical
noncomputable section
variable (a w:ℕ)
abbrev zero_ : Public a w→Bool:=fun _=>false
def clauses:ℕ:=(core a w (zero_ a w)).length
def edges:ℕ:=PermissionDiagonalOrder.total (core a w (zero_ a w))
def records:ℕ:=Fintype.card (Site a w)+clauses a w
abbrev exp_:=lengthExp (records a w) (edges a w)
abbrev k:=exp_ a w-2
abbrev lam:=lambda (records a w) (edges a w)
abbrev blocks:=PermissionUniversalSchedule.copies (lam a w) (exp_ a w)
def γ:Word (k a w+2) 64:=fun _=>0

theorem clauses_ (z:Public a w→Bool):(core a w z).length=clauses a w:=by
  simpa only [List.length_map,clauses] using congrArg List.length (lengths a w z (zero_ a w))
theorem edges_ (z:Public a w→Bool):PermissionDiagonalOrder.total (core a w z)=edges a w:=
  congrArg List.sum (lengths a w z (zero_ a w))

def ordinal (z:Public a w→Bool):Position (core a w z)≃Fin (edges a w):=
  (PermissionDiagonalOrder.numbering (core a w z)).trans (finCongr (edges_ a w z))

def boolCode:Bool≃Fin 2 where
  toFun b:=if b then 1 else 0
  invFun j:=decide (j=1)
  left_inv b:=by cases b <;> rfl
  right_inv j:=by fin_cases j <;> rfl

def index:Fin (edges a w)×Bool↪Copies (blocks a w):=
  let e:Fin (edges a w)×Bool≃Fin (edges a w*2):=(Equiv.prodCongr (Equiv.refl _) boolCode).trans finProdFinEquiv
  let cap:edges a w*2≤blocks a w*4:=by
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm 2] using room (records a w) (edges a w)
  e.toEmbedding.trans ((Fin.castLEEmb cap).trans finProdFinEquiv.symm.toEmbedding)

def assign (z:Public a w→Bool):Position (core a w z)×Bool↪Copies (blocks a w):=
  (Equiv.prodCongr (ordinal a w z) (Equiv.refl _)).toEmbedding.trans (index a w)

theorem at_ordinal (z:Public a w→Bool) (j:Fin (edges a w)) (b:Bool):
    assign a w z ((ordinal a w z).symm j,b)=index a w (j,b):=by
  change index a w ((ordinal a w z) ((ordinal a w z).symm j),b)=_
  rw [Equiv.apply_symm_apply]

theorem identical_pages (z:Public a w→Bool):Set.range (PermissionUniversalSeats.page (γ a w) (assign a w z))=
    Set.range (PermissionUniversalSeats.page (γ a w) (index a w)):=by
  ext p;constructor
  · rintro ⟨⟨i,b⟩,rfl⟩;exact ⟨(ordinal a w z i,b),rfl⟩
  · rintro ⟨⟨i,b⟩,rfl⟩;refine ⟨((ordinal a w z).symm i,b),?_⟩
    exact Prod.ext rfl (at_ordinal a w z i b)

def vacancy (z:Public a w→Bool) (j:PermissionUniversalSeats.Vac (γ a w) (index a w)):
    PermissionUniversalSeats.Vac (γ a w) (assign a w z):=⟨j.val,by rw [identical_pages];exact j.property⟩

theorem original (z:Public a w→Bool) (j:Fin (edges a w)) (b:Bool):
    PermissionUniversalSeats.positions (γ a w) (assign a w z) (.inl ((ordinal a w z).symm j,b))=
      PermissionUniversalSeats.positions (γ a w) (index a w) (.inl (j,b)):=by
  rw [PermissionUniversalSeats.old,PermissionUniversalSeats.old]
  exact congrArg (fun t:Copies (blocks a w)=>(((γ a w,γ a w),t),_)) (at_ordinal a w z j b)
theorem private_ (z:Public a w→Bool) (j:Fin (edges a w)) (b:Bool):
    PermissionUniversalSeats.positions (γ a w) (assign a w z) (.inr (.inl ((ordinal a w z).symm j),b))=
      PermissionUniversalSeats.positions (γ a w) (index a w) (.inr (.inl j,b)):=by
  rw [PermissionUniversalSeats.special,PermissionUniversalSeats.special]
  exact congrArg (fun t:Copies (blocks a w)=>(((γ a w,γ a w),t),_)) (at_ordinal a w z j b)
theorem internal (z:Public a w→Bool) (j:Fin (edges a w)) (side:Bool) (i:Fin (2^(k a w+1)-1)) (b:Bool):
    PermissionUniversalSeats.positions (γ a w) (assign a w z) (.inr (.inr (.inl (((ordinal a w z).symm j,side),i)),b))=
      PermissionUniversalSeats.positions (γ a w) (index a w) (.inr (.inr (.inl ((j,side),i)),b)):=by
  exact congrArg (fun t:Copies (blocks a w)=>(((γ a w,γ a w),t),PermissionUniversalSeats.edgeSlot (.inr (i,b))))
    (at_ordinal a w z j side)
theorem regular (z:Public a w→Bool) (j:PermissionUniversalSeats.Vac (γ a w) (index a w))
    (i:Slot (k a w)×Fin 2) (b:Bool):
    PermissionUniversalSeats.positions (γ a w) (assign a w z) (.inr (.inr (.inr (vacancy a w z j,i)),b))=
      PermissionUniversalSeats.positions (γ a w) (index a w) (.inr (.inr (.inr (j,i)),b)):=by
  cases b <;> rfl

#print axioms identical_pages
#print axioms original
#print axioms regular
end
end Paper7.PermissionFixedSeats
