import Paper7.NativeBarrierHardPinTables
import Paper7.NativeBarrierHardPinSize
namespace Paper7.NativeHardPins.Tables
open DefinitionalCNF
open scoped BigOperators Classical
variable {V:Type} {F:CNF V}
def Record.name (r:Record E) (f:E→H):Record H:=⟨r.ports.map f,r.kind⟩
theorem named (r:Record E) (f:E→H) (s:H→Bool):(r.name f).lookup s=r.lookup (s∘f):=by
  simp [looked,Record.name,List.map_map]
def original (P:Sparse.Ports F):(v:Sparse.Vertex P)→Record (Sparse.Edge P×Bool)
  | .inl ⟨v,q⟩=>(copy P v q).name Subtype.val
  | .inr c=>(clause P c).name Subtype.val

theorem signed (P:Sparse.Ports F) (c:Fin F.length) (s:Sparse.Port P (.inr c)→Bool) {R:Type} [CommRing R]:
    (if (clause P c).lookup s then (1:R) else 0)=Sparse.tensor P (.inr c) s:=by
  rw [looked]
  let val (i:Fin (F[c].length)):=s (Sparse.clausePort P c ⟨⟨c,i⟩,rfl⟩)
  have read_:(((List.ofFn val).zip (F[c].map Prod.snd)).map (fun p=>p.1==p.2))=
      List.ofFn (fun j=>if F[c][j].2 then val j else !(val j)):=by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have h:i<F[c].length:=by simpa using hj
      simp only [List.getElem_map,List.getElem_zip,List.getElem_ofFn]
      cases F[c][i].2 <;>cases val ⟨i,h⟩ <;>rfl
  change (if (((List.ofFn fun i:Fin (F[c].length)=>Sparse.clausePort P c ⟨⟨c,i⟩,rfl⟩).map s).zip (F[c].map Prod.snd)).any (fun p=>p.1==p.2) then (1:R) else 0)=_
  rw [List.map_ofFn]
  change (if ((List.ofFn val).zip (F[c].map Prod.snd)).any (fun p=>p.1==p.2) then (1:R) else 0)=_
  rw [show ((List.ofFn val).zip (F[c].map Prod.snd)).any (fun p=>p.1==p.2)=
      ((((List.ofFn val).zip (F[c].map Prod.snd)).map (fun p=>p.1==p.2)).any id) by simp,read_]
  rfl

theorem original_lookup [Fintype V] (P:Sparse.Ports F) (u:Sparse.Vertex P) (s:Sparse.Edge P×Bool→Bool) {R:Type} [CommRing R]:
    (if (original P u).lookup s then (1:R) else 0)=(Sparse.graph P).lval u s:=by
  cases u with
  | inr c=>rw [original,named];exact signed P c _
  | inl t=>obtain ⟨v,q⟩:=t;rw [original,named]
           change (if _ then (1:R) else 0)=(if Sparse.equal P v q (s∘Subtype.val) then 1 else 0)
           simp only [copied]

theorem added_lookup [Fintype V] (P:Sparse.Ports F) (e:Sparse.Edge P) (s:Sparse.Edge P×Bool→Bool) {R:Type} [CommRing R]:
    (if (subdivide e).lookup s then (1:R) else 0)=(Sparse.graph P).rval e s:=by
  rw [subdivision_value];change (if decide _ then (1:R) else 0)=if _ then 1 else 0;simp

def wires (w g:ℕ):List (CircuitEncoding.Wire (Fin w) g):=(List.ofFn (Sum.inl:Fin w→CircuitEncoding.Wire (Fin w) g))++(List.ofFn (Sum.inr:Fin g→CircuitEncoding.Wire (Fin w) g))
def copiesList (P:Sparse.Ports F) (vs:List V):List (Sparse.Copies P):=vs.flatMap fun v=>List.ofFn fun q=>⟨v,q⟩
def edgesList (P:Sparse.Ports F) (vs:List V):List (Sparse.Edge P):=vs.flatMap fun v=>
  (List.ofFn fun q:Fin (P.degree v)=>(⟨v,.inl q⟩:Sparse.Edge P))++List.ofFn fun q:Fin (P.degree v-3)=>(⟨v,.inr q⟩:Sparse.Edge P)
def file (P:Sparse.Ports F) (vs:List V):List (Record (Sparse.Edge P×Bool)):=
  ((copiesList P vs).map (fun q=>original P (.inl q)))++(List.ofFn fun c=>original P (.inr c))++(edgesList P vs).map subdivide

theorem row_lengths (P:Sparse.Ports F) (vs:List V) (short:∀C∈F,C.length≤3):
    ∀r∈file P vs,r.ports.length≤3:=by
  intro r h
  rcases List.mem_append.mp h with old_|new_
  · rcases List.mem_append.mp old_ with cp|cl
    · obtain ⟨⟨v,q⟩,_,rfl⟩:=List.mem_map.mp cp
      simpa only [original,Record.name,List.length_map,copy] using local_size (P.degree v) q
    · obtain ⟨c,rfl⟩:=List.mem_ofFn.mp cl
      simpa [original,Record.name,clause] using short F[c] (List.getElem_mem ..)
  · obtain ⟨e,_,rfl⟩:=List.mem_map.mp new_;simp [subdivide]

end Paper7.NativeHardPins.Tables
#print axioms Paper7.NativeHardPins.Tables.original_lookup
#print axioms Paper7.NativeHardPins.Tables.added_lookup

