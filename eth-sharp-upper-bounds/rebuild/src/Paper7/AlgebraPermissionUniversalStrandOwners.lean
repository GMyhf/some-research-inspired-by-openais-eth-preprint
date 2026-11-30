import Paper7.AlgebraPermissionUniversalStrandCheck
import Paper7.AlgebraPermissionUniversalWarp
import Paper7.AlgebraPermissionUniversalFiller

/-! Ownership and the two actual families of tests in the four-seat
construction. Its first test is a permutation of the owned padding
columns. The second tests form a computed partial injection. -/
namespace Paper7.PermissionUniversalStrandOwners
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalStrandCheck PermissionUniversalStrandLayout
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
theorem pos (j:ℕ):0<j+2:=by omega
local notation "ha" => pos k
local notation "t" => prev (k+2)

noncomputable def rho:Filler loc≃Filler loc:=Equiv.sumCongr (Equiv.refl _) ((opposite loc good).prodCongr (Equiv.refl (Fin 2)))

theorem active (j:ℕ):ModeLabels.Active 0 (prev j):=by refine ⟨-1,?_⟩;rw [prev_node];norm_num

theorem first (y:Filler loc):Reads L t (.inr (.inr y,true)) (.inr (.inr (rho loc good y))):=by
  rcases y with e|⟨v,j⟩
  · exact chosen P loc good own T e
  · exact vacant P loc good own T v j

theorem check (y:Filler loc):(O).cg (.inr (.inr (rho loc good y)))=(O).rg (.inr (.inr y,true)):=
  reads_owner L O S ha t (printed 0) (active _) (first P loc good own T y)

variable (g:Fin r) (left:∀v,l v 0=g) (right:∀e,c e 0=g)

include left in
theorem old_row (v:V):(O).rg (.inl v)=g:=left v

include right in
theorem old_col (e:E):(O).cg (.inl e)=g:=right e

include left in
theorem special_row (u:A) (s:Bool):(O).rg (.inr (.inl u,s))=g:=by
  change (cell (PermissionUniversalStrand.positions P loc good (.inr (.inl u,s)))).1 0=g
  rw [PermissionUniversalStrand.bridge,load];apply left

include right in
theorem special_col (u:A):(O).cg (.inr (.inl u))=g:=by
  change (cell (PermissionUniversalStrand.positions P loc good (.inr (.inl u,false)))).2 0=g
  rw [PermissionUniversalStrand.bridge,load];apply right

abbrev FRow:={f:Filler loc // (O).rg (.inr (.inr f,true))=g}
abbrev FCol:={f:Filler loc // (O).cg (.inr (.inr f))=g}

noncomputable def perm:FRow P loc good own T l c load bundle g≃FCol P loc good own T l c load bundle g where
  toFun f:=⟨rho loc good f.val,(check P loc good own T l c load bundle f.val).trans f.property⟩
  invFun f:=⟨(rho loc good).symm f.val,by rw [←check,Equiv.apply_symm_apply];exact f.property⟩
  left_inv f:=Subtype.ext ((rho loc good).symm_apply_apply f.val)
  right_inv f:=Subtype.ext ((rho loc good).apply_symm_apply f.val)

noncomputable def second:{u:A // Live P loc u}↪FCol P loc good own T l c load bundle g where
  toFun u:=⟨extra P loc good u,(reads_owner L O S ha t (printed 0) (active _) (reads_extra P loc good own T u)).trans
    (special_row P loc good own T l c load bundle g left u.val true)⟩
  inj':=fun _ _ h=>extra_inj P loc good (congrArg Subtype.val h)

noncomputable def ownerSplit:(E⊕(A⊕FCol P loc good own T l c load bundle g))≃Owned L O g where
  toFun u:=u.elim (fun e=>⟨.inl e,old_col P loc good own T l c load bundle g right e⟩)
    (fun q=>q.elim (fun a=>⟨.inr (.inl a),special_col P loc good own T l c load bundle g right a⟩)
      (fun f=>⟨.inr (.inr f.val),f.property⟩))
  invFun q:=match q with
    | ⟨.inl e,_⟩=>.inl e
    | ⟨.inr (.inl a),_⟩=>.inr (.inl a)
    | ⟨.inr (.inr f),h⟩=>.inr (.inr ⟨f,h⟩)
  left_inv q:=by rcases q with e|a|f <;> rfl
  right_inv q:=by rcases q with ⟨e|a|f,h⟩ <;> rfl

#print axioms check
#print axioms second
#print axioms ownerSplit
end Paper7.PermissionUniversalStrandOwners
