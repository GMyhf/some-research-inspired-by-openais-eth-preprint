import Paper7.NativeDfsPlacedNetwork

/-! Index the actual emitted child edges in the two old-edge orders.
A matching parent edge may contribute both halves to one group.
The old-vertex indices are compressed in the original order on
each side; every physical packet retains its published index. -/
noncomputable section
namespace Paper7.NativeDfsNetwork
open NativeNetwork NativePackets NativeTiles ModeLabels NativePhysicalSlots
variable {E V W gcount:ℕ}

def flag (tag:Fin V→Fin gcount) (g:Fin gcount) (i:Fin V):Bool:=decide (tag i=g)
def amount (tag:Fin V→Fin gcount) (g:Fin gcount):ℕ:=(slots (flag tag g)).length
def number (tag:Fin V→Fin gcount) (g:Fin gcount):{i:Fin V // tag i=g}≃Fin (amount tag g) where
  toFun i:=ordinal _ i.val (by simp only [flag,decide_eq_true_eq];exact i.property)
  invFun j:=⟨physical (flag tag g) j,by simpa only [flag,decide_eq_true_eq] using occupied (flag tag g) j⟩
  left_inv i:=Subtype.ext (occupied_ordinal ..)
  right_inv j:=ordinal_occupied ..

def flattenPort {J K:Type} (id:J→K) (tag:K→Fin gcount) (g:Fin gcount):
    ((v:{v:K // tag v=g})×{e:J // id e=v.val})≃{e:J // tag (id e)=g} where
  toFun x:=⟨x.2.val,(congrArg tag x.2.property).trans x.1.property⟩
  invFun e:=⟨⟨id e.val,e.property⟩,⟨e.val,rfl⟩⟩
  left_inv x:=by rcases x with ⟨⟨v,hv⟩,e,eq_⟩;change id e=v at eq_;subst v;rfl
  right_inv _:=rfl

variable {R:Type} [CommRing R] {a P d:ℕ} {T:Net R} (F:Packing T a P) (O:Ownership F d gcount)

def rowHalf (g:Fin gcount):ChildRows F O g≃{e:T.E // O.rg (T.left e)=g}:=
  (Equiv.ofBijective (PersistedPorts.rowFiber F O g) (PersistedPorts.row_bijective F O g)).trans (flattenPort T.left O.rg g)
def colHalf (g:Fin gcount):ChildCols F O g≃{e:T.E // O.cg (T.right e)=g}:=
  (Equiv.ofBijective (PersistedPorts.colFiber F O g) (PersistedPorts.col_bijective F O g)).trans (flattenPort T.right O.cg g)
def halves (g:Fin gcount):ChildEdge F O g≃
    ({e:T.E // O.rg (T.left e)=g}⊕{e:T.E // O.cg (T.right e)=g}):=
  Equiv.sumCongr (rowHalf F O g) (colHalf F O g)

def childE (x:Fin E→Fin V) (y:Fin E→Fin W) (r:Fin V→Fin gcount) (c:Fin W→Fin gcount) (g:Fin gcount):ℕ:=
  amount (r∘x) g+amount (c∘y) g
def childV (r:Fin V→Fin gcount) (c:Fin W→Fin gcount) (g:Fin gcount):ℕ:=amount r g+amount c g

def halfNumber (x:Fin E→Fin V) (y:Fin E→Fin W) (r:Fin V→Fin gcount) (c:Fin W→Fin gcount) (g:Fin gcount):
    ({e:Fin E // r (x e)=g}⊕{e:Fin E // c (y e)=g})≃Fin (childE x y r c g):=
  (Equiv.sumCongr (number (r∘x) g) (number (c∘y) g)).trans finSumFinEquiv
def oldNumber (r:Fin V→Fin gcount) (c:Fin W→Fin gcount) (g:Fin gcount):
    ({v:Fin V // r v=g}⊕{w:Fin W // c w=g})≃Fin (childV r c g):=
  (Equiv.sumCongr (number r g) (number c g)).trans finSumFinEquiv

def halfOwner (x:Fin E→Fin V) (y:Fin E→Fin W) (r:Fin V→Fin gcount) (c:Fin W→Fin gcount) (g:Fin gcount):
    ({e:Fin E // r (x e)=g}⊕{e:Fin E // c (y e)=g})→({v:Fin V // r v=g}⊕{w:Fin W // c w=g}):=
  Sum.elim (fun i=>.inl ⟨x i.val,i.property⟩) (fun j=>.inr ⟨y j.val,j.property⟩)
def halfEdge {l r:Fin E→Prop}:({i:Fin E // l i}⊕{j:Fin E // r j})→Fin E:=Sum.elim Subtype.val Subtype.val
def leftID (x:Fin E→Fin V) (y:Fin E→Fin W) (r:Fin V→Fin gcount) (c:Fin W→Fin gcount) (g:Fin gcount)
    (j:Fin (childE x y r c g)):Fin (childV r c g):=
  oldNumber r c g (halfOwner x y r c g ((halfNumber x y r c g).symm j))
def rightID (x:Fin E→Fin V) (y:Fin E→Fin W) (r:Fin V→Fin gcount) (c:Fin W→Fin gcount) (g:Fin gcount)
    (e:Locations a P E) (j:Fin (childE x y r c g)):Fin P:=(e (halfEdge ((halfNumber x y r c g).symm j))).1

end Paper7.NativeDfsNetwork
#print axioms Paper7.NativeDfsNetwork.rowHalf
