import Paper7.DNNFOriginalRawOutput

/-! Transport an ordinary primal decomposition along the injective physical
word representation. This preserves connectedness, widths and pairwise
clause coverage even when a binary name space has unused bit strings. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinarySource DefinitionalCNF Finset
variable {V W : Type} [DecidableEq V] [DecidableEq W]

def renameShape (g : V→W) : Shape V→Shape W
  | .bag xs => .bag (xs.map g)
  | .attach p q => .attach (renameShape g p) (renameShape g q)

def renameVertex (g : V→W) : (s : Shape V)→s.asTree.Vertex→(renameShape g s).asTree.Vertex
  | .bag _,_ => ()
  | .attach p q,i => Sum.map (renameVertex g p) (renameVertex g q) i

theorem list_image (g : V→W) (xs : List V) : (xs.map g).toFinset=xs.toFinset.image g := by
  ext x
  simp

theorem rename_at (g : V→W) (s : Shape V) (i : s.asTree.Vertex) :
    (renameShape g s).asTree.atBag (renameVertex g s i) = (s.asTree.atBag i).image g := by
  induction s with
  | bag xs => exact list_image _ _
  | attach p q hp hq => cases i with | inl i => exact hp i | inr i => exact hq i

theorem rename_root (g : V→W) (s : Shape V) : (renameShape g s).asTree.bag=s.asTree.bag.image g := by
  induction s with | bag xs => exact list_image _ _ | attach p _ hp _ => exact hp

theorem rename_scope (g : V→W) (s : Shape V) : (renameShape g s).asTree.scope=s.asTree.scope.image g := by
  induction s with
  | bag xs => exact list_image _ _
  | attach p q hp hq => simp only [renameShape,Shape.asTree,Tree.scope,hp,hq,image_union]

theorem rename_width (g : V→W) (inj : Function.Injective g) (s : Shape V) (w : ℕ) :
    (renameShape g s).asTree.bounded w ↔ s.asTree.bounded w := by
  induction s with
  | bag xs =>
    change (xs.map g).toFinset.card≤w ↔ xs.toFinset.card≤w
    rw [list_image,card_image_of_injective _ inj]
  | attach p q hp hq => exact and_congr hp hq

theorem rename_connected (g : V→W) (inj : Function.Injective g) (s : Shape V) (h : s.asTree.connected) :
    (renameShape g s).asTree.connected := by
  induction s with
  | bag xs => exact fun _ _ _ hin _=>hin
  | attach p q hp hq =>
    obtain ⟨l,r,edge⟩ := (Tree.connected_iff _ _).mp h
    apply (Tree.connected_iff _ _).mpr
    refine ⟨hp l,hq r,?_⟩
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    rw [rename_scope] at a b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨z,bz,same⟩ := mem_image.mp b
    have bx := inj same ▸ bz
    obtain ⟨px,qx⟩ := mem_inter.mp (edge (mem_inter.mpr ⟨hx,bx⟩))
    rw [rename_root,rename_root]
    exact mem_inter.mpr ⟨mem_image_of_mem _ px,mem_image_of_mem _ qx⟩

theorem rename_vars (g : V→W) (c : Clause V) :
    clauseVars (c.map (fun l=>(g l.1,l.2)))=(clauseVars c).image g := by
  unfold clauseVars
  rw [←list_image]
  simp only [List.map_map,Function.comp_def]

theorem rename_primal (g : V→W) (s : Shape V) (F : CNF V) (h : s.asTree.primal F) :
    (renameShape g s).asTree.primal (rename g F) := by
  intro clause_ hcl u hu v hv
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hcl
  rw [rename_vars] at hu hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨i,xi,yi⟩ := h c mem x hx y hy
  exact ⟨renameVertex g s i,(rename_at g s i) ▸ mem_image_of_mem _ xi,(rename_at g s i) ▸ mem_image_of_mem _ yi⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.rename_connected
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.rename_primal
