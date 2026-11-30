import Paper7.NativeDfsHistoryFrames
import Paper7.NativeDfsBirthWord
/-! The number of compressed incident bits survives every old-half
reindex. For a newly created packet the port count is exactly the
right-hand incidence of its birth graph. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsNetwork NativeDfsNetwork.PortWords NativeDfsNetwork.Directory NativeDfsNetwork.Directory.Creation
open NativeDfsLeaf NativeDfsLeaf.OwnerFile NativePhysicalSlots NativePhysicalSlots.Packing

def portCount (x:Fin E→Fin V) (v:ℕ):ℕ:=(slots (fun e=>decide ((x e).val=v))).length
def arity (x:Fin E→Fin V) (y:Fin E→Fin H) (v:ℕ):ℕ:=if v<V then portCount x v else portCount y (v-V)

theorem count_at (x:Fin E→Fin V) (v:Fin V):portCount x v.val=(slots (incidents x v)).length:=by
  unfold portCount incidents
  apply congrArg (fun b=> (slots b).length)
  funext q;simp only [Fin.ext_iff]

theorem left_arity (x:Fin E→Fin V) (y:Fin E→Fin H) (v:Fin V):arity x y v.val=(slots (incidents x v)).length:=by
  rw [arity,if_pos v.isLt,count_at]
theorem right_arity (x:Fin E→Fin V) (y:Fin E→Fin H) (v:Fin H):arity x y (V+v.val)=(slots (incidents y v)).length:=by
  rw [arity,if_neg (by omega),Nat.add_sub_cancel_left,count_at]

theorem left_bits (g:Geometry) (σ:Fin g.E→Bool) (v:Fin g.V):
    (Query.mk g σ (Fin.castAdd g.H v)).ports=word g.x v σ:=by
  simp [Query.ports,Query.spin,Query.localID,Query.left]
  exact left_ports ..
theorem right_bits (g:Geometry) (σ:Fin g.E→Bool) (v:Fin g.H):
    (Query.mk g σ (Fin.natAdd g.V v)).ports=word g.y v σ:=by
  simp [Query.ports,Query.spin,Query.localID,Query.left]
  exact right_ports ..

theorem query_length (q:Query):q.ports.length=arity q.g.x q.g.y q.i.val:=by
  obtain ⟨g,σ,i⟩:=q
  refine Fin.addCases (fun v=>?_) (fun v=>?_) i
  · rw [left_bits,compressed_length,Fin.coe_castAdd,left_arity]
  · rw [right_bits,compressed_length,Fin.coe_natAdd,right_arity]

theorem realizes (g:Geometry) (i:Fin (g.V+g.H)) (bs:List Bool) (len:bs.length=arity g.x g.y i.val):
    ∃σ:Fin g.E→Bool,(Query.mk g σ i).ports=bs:=by
  revert len
  refine Fin.addCases (fun v=>?_) (fun v=>?_) i
  · intro fit;rw [Fin.coe_castAdd,left_arity] at fit
    exact ⟨spread g.x v bs,(left_bits ..).trans (spread_word g.x v bs fit)⟩
  · intro fit;rw [Fin.coe_natAdd,right_arity] at fit
    exact ⟨spread g.y v bs,(right_bits ..).trans (spread_word g.y v bs fit)⟩

def Site.arity (g:OriginalGraph) (v:ℕ):Site→ℕ
  | .original=>History.arity g.x g.y v
  | .packet z=>portCount z.q.geometry.y v

theorem inherited_count (q:Group) (v:Fin (childV q.r q.c q.g)):
    arity q.geometry.x q.geometry.y v.val=arity q.s.x q.s.y (parentID q.r q.c q.g ((oldNumber q.r q.c q.g).symm v)).val:=by
  obtain ⟨k,rfl⟩:=(oldNumber q.r q.c q.g).surjective v
  rw [Equiv.symm_apply_apply]
  let σ:Fin q.geometry.E→Bool:=fun _=>false
  cases k with
  | inl a=>
    have saved:=congrArg List.length (row_word q.s.x q.s.y q.r q.c q.g a σ)
    rw [compressed_length,List.length_ofFn] at saved
    exact (left_arity q.geometry.x q.geometry.y _).trans (saved.trans (left_arity q.s.x q.s.y a.val).symm)
  | inr a=>
    have saved:=congrArg List.length (col_word q.s.x q.s.y q.r q.c q.g a σ)
    rw [compressed_length,List.length_ofFn] at saved
    exact (left_arity q.geometry.x q.geometry.y _).trans (saved.trans (right_arity q.s.x q.s.y a.val).symm)

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.inherited_count
#print axioms Paper7.NativeDfsActive.History.realizes
