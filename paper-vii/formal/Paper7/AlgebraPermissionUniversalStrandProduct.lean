import Paper7.AlgebraPermissionUniversalStrandRows

/-! All rows of the actual group, including every independent padding test. -/
set_option maxHeartbeats 1200000
namespace Paper7.PermissionUniversalStrandProduct
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalStrandCheck PermissionUniversalStrandLayout PermissionUniversalStrandOwners PermissionUniversalStrandRows
  PermissionUniversalVertex ZeroMode
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E A V R:Type} [Fintype E] [Fintype A] [Fintype V] [CommRing R] {k r b:ℕ}
  (P:A×Bool≃E×Bool) (loc:E×Bool↪Segment k r b) (good:∀e,Core (cell (seat (loc e) 0)))
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
  (l:V→Word (k+2) r) (c:E→Word (k+2) r) (load:∀q,cell (seat (loc q) 0)=(l (own q),c q.1))
  (bundle:∀u,c (P (u,false)).1=c (P (u,true)).1)
local notation "L" => packing P loc good own T
local notation "O" => groups P loc good own T l c load bundle
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "D" => binary own T (fun _:PermissionUniversalStrand.Units (A:=A) loc=>false)
local notation "ha" => pos k
local notation "t" => prev (k+2)
variable (g:Fin r) (left:∀v,l v 0=g) (right:∀e,c e 0=g)
local notation "F" => FCol P loc good own T l c load bundle g
local notation "B" => FRow P loc good own T l c load bundle g
local notation "π" => perm P loc good own T l c load bundle g
local notation "J" => ownerSplit P loc good own T l c load bundle g right
local notation "H" => second P loc good own T l c load bundle g left

def tag:V⊕(A⊕B)→V⊕(PermissionUniversalStrand.Units (A:=A) loc×Bool)
  | .inl v=>.inl v
  | .inr (.inl a)=>.inr (.inl a,true)
  | .inr (.inr f)=>.inr (.inr f.val,true)

theorem unique:Function.Injective (tag P loc good own T l c load bundle g):=by
  rintro (v|a|f) (v'|a'|f') h <;> simp only [tag,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,and_true,reduceCtorEq] at h ⊢
  all_goals first | exact h | contradiction | exact Subtype.ext h

noncomputable def kept:V⊕(A⊕B)↪Vert L O g where
  toFun q:=⟨tag P loc good own T l c load bundle g q,by
    rcases q with v|a|f
    · exact left v
    · exact special_row P loc good own T l c load bundle g left a true
    · exact f.property⟩
  inj':=fun _ _ h=>unique P loc good own T l c load bundle g (congrArg Subtype.val h)

omit [Fintype E] in
theorem live_prod (f:{a:A // Live P loc a}→R):
    (∏a:A,if h:Live P loc a then f ⟨a,h⟩ else 1)=∏u:{a:A // Live P loc a},f u:=by
  let emb:{a:A // Live P loc a}↪A:=⟨Subtype.val,Subtype.val_injective⟩
  let q (a:A):R:=if h:Live P loc a then f ⟨a,h⟩ else 1
  change (∏a,q a)=_
  rw [PermissionUniversalExtra.ones emb q (fun a no=>dif_neg (fun h=>no ⟨⟨a,h⟩,rfl⟩))]
  apply Finset.prod_congr rfl;intro i _;exact dif_pos i.property

include left right in
theorem product (x:Owned L O g→Bool):
    (∏v:Vert L O g,term P loc good own T l c load bundle g x v)=
    (∏v:V,PermissionUniversalWarp.port own T (-1) (fun q=>x (J (.inr (.inl (P.symm q).1)))) v)*
      ((∏f:F,PermissionUniversalFiller.test (x (J (.inr (.inr f)))))*
      ∏u:{a:A // Live P loc a},PermissionUniversalFiller.test (x (J (.inr (.inr (H u)))))):=by
  let ins:=kept P loc good own T l c load bundle g left
  let term_:=term P loc good own T l c load bundle g x
  have all_: (∏v,term_ v)=∏v,term_ (ins v):=PermissionUniversalExtra.ones ins term_ (by
    rintro ⟨v|⟨a|f,s⟩,h⟩ outside
    · exact (outside ⟨.inl v,rfl⟩).elim
    · cases s
      · exact free P loc good own T l c load bundle g x _ h
      · exact (outside ⟨.inr (.inl a),rfl⟩).elim
    · cases s
      · exact free P loc good own T l c load bundle g x _ h
      · exact (outside ⟨.inr (.inr ⟨f,h⟩),rfl⟩).elim)
  change (∏v,term_ v)=_
  rw [all_,Fintype.prod_sum_type,Fintype.prod_sum_type]
  have hard_ (v:V):term_ (ins (.inl v))=_:=hard_value P loc good own T l c load bundle g left right x v
  have f (u:B):term_ (ins (.inr (.inr u)))=_:=first_value P loc good own T l c load bundle g right x u
  have s (u:A):term_ (ins (.inr (.inl u)))=_:=second_value P loc good own T l c load bundle g left right x u
  simp_rw [hard_,s,f]
  rw [live_prod P loc (fun u=>PermissionUniversalFiller.test (R:=R) (x (J (.inr (.inr (H u)))))),←(π).prod_comp (fun y:F=>PermissionUniversalFiller.test (R:=R) (x (J (.inr (.inr y)))))]
  rw [mul_comm (∏u:{a:A // Live P loc a},_)]

#print axioms product
end Paper7.PermissionUniversalStrandProduct
