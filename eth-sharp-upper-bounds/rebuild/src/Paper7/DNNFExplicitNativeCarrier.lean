import Paper7.DNNFExplicitPinnedSignLocations
import Paper7.DNNFExplicitPinnedBinary

/-! The native incidence carrier is fixed before the private signs
are given. Every retained directed occurrence receives its own row,
even when another label prints the same unordered edge. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open DefinitionalCNF PinnedFile

abbrev Variable (N:ℕ):=Fin (N*N)
abbrev Arc (N:ℕ):=Fin (Printed.entries N).length
abbrev Wire (N:ℕ):=Variable N⊕(Arc N×Bool)
abbrev Site (N:ℕ):=Variable N⊕(Variable N⊕Arc N)

def vname (N:ℕ) [NeZero N]:Square N≃Variable N where
  toFun:=name N
  invFun i:=let p:Fin N×Fin N:=finProdFinEquiv.symm i;Printed.vertex N (p.1,p.2)
  left_inv v:=by
    change Printed.vertex N (((finProdFinEquiv.symm (finProdFinEquiv (coords N v))).1:ℕ),
      ((finProdFinEquiv.symm (finProdFinEquiv (coords N v))).2:ℕ))=v
    simp [coords,Printed.vertex]
  right_inv i:=by
    obtain ⟨⟨p,q⟩,rfl⟩:=finProdFinEquiv.surjective i
    change name N (Printed.vertex N (((finProdFinEquiv.symm (finProdFinEquiv (p,q))).1:ℕ),
      ((finProdFinEquiv.symm (finProdFinEquiv (p,q))).2:ℕ)))=_
    rw [Equiv.symm_apply_apply];apply Fin.ext
    rw [name_at N p.val q.val p.isLt q.isLt];change p.val*N+q.val=q.val+N*p.val;ac_rfl

theorem native_order (N:ℕ) [NeZero N]:(vertices N).map (name N)=List.finRange (N*N):=by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [List.map_map,List.map_coe_finRange]
  let f:=fun v:Square N=>(name N v).val
  change (vertices N).map f=_
  have hex:((vertices N).map f)=eachPoint N (fun x y=>[f (Printed.vertex N (x,y))]):=by
    rw [←singletons];apply vertex_grid
  have seq:=lines N N (fun t=>[t])
  rw [hex,←show (List.range (N*N)).flatMap (fun t=>[t])=List.range (N*N) by rw [singletons,List.map_id_fun'];rfl]
  apply Eq.trans _ seq
  unfold eachPoint;apply List.flatMap_congr;intro x hx;apply List.flatMap_congr;intro y hy
  exact congrArg (fun z:ℕ=>[z]) (name_at N x y (List.mem_range.mp hx) (List.mem_range.mp hy))

def endpoint (N:ℕ) [NeZero N] (e:Arc N) (b:Bool):Variable N:=
  let a:=(Printed.entries N)[e]
  name N (Printed.vertex N (if b then a.2 else a.1))
def variableAt (N:ℕ) [NeZero N]:Wire N→Variable N:=Sum.elim id fun e=>endpoint N e.1 e.2
def clauseAt (N:ℕ):Wire N→Variable N⊕Arc N:=Sum.elim Sum.inl (Sum.inr ∘ Prod.fst)
def owner (N:ℕ) [NeZero N] (p:Wire N×Bool):Site N:=
  if p.2 then .inr (clauseAt N p.1) else .inl (variableAt N p.1)

def ordinaryRows (N:ℕ) [NeZero N] (s:Variable N→Bool):CNF (Variable N):=
  List.ofFn (fun i:Variable N=>[(i,s i)])++
  List.ofFn (fun e:Arc N=>[(endpoint N e false,true),(endpoint N e true,true)])
theorem typed_source (N:ℕ) [NeZero N] (s:Variable N→Bool):ordinaryRows N s=ordinary N s:=by
  unfold ordinaryRows ordinary pins
  congr 1
  · rw [List.ofFn_eq_map,←native_order N,List.map_map];rfl
  · rw [←List.ofFn_getElem_eq_map];rfl

theorem edges (N:ℕ) [NeZero N] (s:Variable N→Bool):
    (∀i:Arc N,s (endpoint N i false)=true ∨ s (endpoint N i true)=true) ↔ (graph N).pos (s ∘ name N):=by
  rw [←Printed.entries_pos];constructor
  · intro h e he
    obtain ⟨a,mem,rfl⟩:=List.mem_map.mp he
    obtain ⟨j,hj,eq⟩:=List.getElem_of_mem mem
    rw [←eq];exact h ⟨j,hj⟩
  · intro h i;exact h _ (List.mem_map_of_mem (List.getElem_mem i.isLt))

theorem occurrences (N:ℕ):Fintype.card (Wire N)=N*N+2*(Printed.entries N).length:=by
  simp [Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
theorem vertices_ (N:ℕ):Fintype.card (Site N)=2*(N*N)+(Printed.entries N).length:=by
  simp [Fintype.card_sum];omega

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.typed_source
#print axioms Paper7.DNNF.Explicit.NativeLayout.edges
