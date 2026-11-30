import Paper7.DNNFExplicitPinnedFormula

/-! Field-by-field identity with the indexed clause grammar. Unit
polarity is the original input bit. Every remaining sign encodes a
positive edge literal. The vertex order is the original lexicographic
product, including its row-major addresses. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open DefinitionalCNF

def pinBits (B j:ℕ) (b:Bool):=[true,false,b]++CircuitEncoding.Code.field B j
def pairBits (N B:ℕ) (e:Printed.Edge):=
  [true,true,false,true]++CircuitEncoding.Code.field B (e.1.1*N+e.1.2)++
    (true::CircuitEncoding.Code.field B (e.2.1*N+e.2.2))
def eachPoint (n:ℕ) (f:ℕ→ℕ→List X):=(List.range n).flatMap fun x=>(List.range n).flatMap (f x)
theorem vertex_grid (N:ℕ) (f:Square N→List X):
    (vertices N).flatMap f=eachPoint N (fun x y=>f (Printed.vertex N (x,y))):=by
  rw [vertices,List.flatMap_map]
  simp only [List.product,List.flatMap_assoc,List.flatMap_map]
  change (List.finRange N).flatMap (fun x=>(List.finRange N).flatMap (fun y=>f (Printed.vertex N (x.val,y.val))))=_
  unfold eachPoint
  rw [←List.map_coe_finRange N,List.flatMap_map];simp only [List.flatMap_map]

theorem clause_bytes (B:ℕ) (F:CNF (Fin n)):PermissionIndexedFile.clauses B F=
    F.flatMap (fun c=>List.replicate c.length true++[false]++PermissionIndexedFile.literals B c):=by
  induction F with
  | nil=>rfl
  | cons c cs ih=>simp only [PermissionIndexedFile.clauses,List.flatMap_cons,ih]
def bound (N:ℕ):=N*N+(Printed.entries N).length
def total (N:ℕ):=N*N+bound N+1
def digits (N:ℕ):=BitStream.addressWidth (total N)
theorem source_size (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):
    PermissionIndexedFile.width (N*N) (ordinary N z).length=digits N:=by rw [clauses];rfl

theorem content (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):
    file N z=(List.replicate (digits N) true++[false])++
      (CircuitEncoding.Code.field (digits N) (N*N)++(CircuitEncoding.Code.field (digits N) (bound N)++
      (eachPoint N (fun x y=>pinBits (digits N) (x*N+y) (z (name N (Printed.vertex N (x,y)))))++
        (Printed.entries N).flatMap (pairBits N (digits N))))):=by
  let B:=digits N
  let frame (c:Clause (Fin (N*N))):=List.replicate c.length true++[false]++PermissionIndexedFile.literals B c
  have one (v:Square N):frame [(name N v,z (name N v))]=pinBits B (name N v).val (z (name N v)):=by
    simp [frame,pinBits,PermissionIndexedFile.literals]
  have two (e:Printed.Edge) (in_:e∈Printed.entries N):frame (pair N e)=pairBits N B e:=by
    obtain ⟨a,b,c,d⟩:=CompactFile.ranges N e in_
    obtain ⟨⟨x,y⟩,u,v⟩:=e
    simp only [frame,pair,pairBits,PermissionIndexedFile.literals,List.length_cons,List.length_nil,
      name_at N x y a b,name_at N u v c d,List.append_nil,List.cons_append,List.nil_append,List.append_assoc]
    rfl
  have p:(pins N z).flatMap frame=eachPoint N (fun x y=>pinBits B (x*N+y) (z (name N (Printed.vertex N (x,y))))):=by
    rw [pins,List.flatMap_map];simp only [one,vertex_grid,eachPoint]
    apply List.flatMap_congr;intro x hx;apply List.flatMap_congr;intro y hy
    rw [name_at N x y (List.mem_range.mp hx) (List.mem_range.mp hy)]
  have e:((Printed.entries N).map (pair N)).flatMap frame=(Printed.entries N).flatMap (pairBits N B):=by
    rw [List.flatMap_map];apply List.flatMap_congr;intro a h;exact two a h
  have body:PermissionIndexedFile.clauses B (ordinary N z)=_:=clause_bytes B (ordinary N z)
  change PermissionIndexedFile.clauses B (ordinary N z)=(ordinary N z).flatMap frame at body
  have middle:(ordinary N z).flatMap frame=eachPoint N (fun x y=>pinBits B (x*N+y) (z (name N (Printed.vertex N (x,y)))))++(Printed.entries N).flatMap (pairBits N B):=by
    rw [ordinary,List.flatMap_append,p,e]
  rw [file,PermissionIndexedFile.write,source_size,clauses]
  change (_++_++_++_++PermissionIndexedFile.clauses B (ordinary N z))=_
  rw [body.trans middle];simp only [List.append_assoc];rfl

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.content
