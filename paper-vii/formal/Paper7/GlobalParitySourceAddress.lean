import Paper7.GlobalParitySourceArc

/-! Decode a public numerical vertex into a genuine connector or an
occurrence endpoint. The uniqueness proof uses the same connector-first
numbering as the original unweighted directed graph. -/
namespace Paper7.GlobalParitySourceAddress
open DefinitionalCNF PermissionDiagonalOrder GlobalParityHamiltonianGraph GlobalParityHamiltonianSource
open GlobalParityHamiltonianHard GlobalParitySourceLogic GlobalParitySourceLanes GlobalParitySourceArc
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
def sum_ (f:α→Query d):List α→Query d
  | []=>value False | j::js=>.or (f j) (sum_ f js)
theorem summands (F:CNF (Fin n)) (f:α→Query d) (L:List α) (v:Fin d→ℕ):
    (sum_ f L).holds F v ↔ ∃j∈L,(f j).holds F v:=by
  induction L with
  | nil=>simp [sum_,truth]
  | cons x xs ih=>change (_ ∨ (sum_ f xs).holds F v)↔_;rw [ih];simp only [List.mem_cons,exists_eq_or_imp]
def limit (N M:Term d):=(N.plus M).plus (.constant 3)
def offset (S p:Term d) (j:Fin 3):=S.plus ((Term.constant j.val).plus ((Term.constant 3).times p))
def choose (S H r:Term d) (head:Query d) (tail:Fin 3→Query (d+1)):Query d:=
  .or (.and (lt_ r S) head) (.ex H (sum_ (fun j=>.and (eq_ r.up (offset S.up index j)) (tail j)) (List.finRange 3)))
theorem marked {n m h:ℕ} (k:Fin (n+m+3)):(ids n m h (mark k)).val=k.val:=rfl
theorem site {n m h:ℕ} (p:Fin h) (j:Fin 3):(ids n m h (port p j)).val=n+m+3+(j.val+3*p.val):=rfl
theorem offset_ (S:Term d) (v:Fin d→ℕ) (p:ℕ) (j:Fin 3):
    (offset S.up index j).eval (extend v p)=S.eval v+(j.val+3*p):=by
  simp only [offset,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index_value]
theorem chosen (F:CNF (Fin n)) (S H r:Term d) (head:Query d) (tail:Fin 3→Query (d+1)) (v:Fin d→ℕ)
    (Q:Vertex n m h→Prop) (z:Vertex n m h) (ss:S.eval v=n+m+3) (hh:H.eval v=h)
    (name:r.eval v=(ids n m h z).val)
    (markers:∀k:Fin (n+m+3),r.eval v=k.val→(head.holds F v↔Q (mark k)))
    (sites:∀(p:Fin h) (j:Fin 3),(tail j).holds F (extend v p.val) ↔ Q (port p j)):
    (choose S H r head tail).holds F v↔Q z:=by
  change ((lt_ r S).holds F v ∧ head.holds F v ∨ ∃p<H.eval v,(sum_ _ _).holds F (extend v p))↔_
  simp only [lt_ok,ss,hh,summands,List.mem_finRange,true_and]
  have lookup (p:ℕ) (j:Fin 3):
      ((Query.and (eq_ r.up (offset S.up index j)) (tail j)).holds F (extend v p))↔
      r.eval v=n+m+3+(j.val+3*p) ∧ (tail j).holds F (extend v p):=by
    change (_=_ ∧ _)↔_;rw [Term.lifted,offset_,ss]
  simp only [lookup]
  constructor
  · rintro (⟨small,yes⟩|⟨p,hp,j,eq,yes⟩)
    · let k:Fin (n+m+3):=⟨r.eval v,small⟩
      have same:mark k=z:=(ids n m h).injective (Fin.ext ((marked (h:=h) k).trans name))
      exact same ▸ (markers k rfl).mp yes
    · let t:Fin h:=⟨p,hp⟩
      have same:port t j=z:=(ids n m h).injective (Fin.ext ((site (n:=n) (m:=m) t j).trans (eq.symm.trans name)))
      exact same ▸ (sites t j).mp yes
  · intro yes;rcases z with k|⟨p,j⟩
    · have eq:r.eval v=k.val:=name.trans (marked k)
      exact Or.inl ⟨eq ▸ k.isLt,(markers k eq).mpr yes⟩
    · exact Or.inr ⟨p.val,p.isLt,j,name.trans (site p j),(sites p j).mpr yes⟩

def second (N M H y:Term d) (src:Label d):Query d:=
  choose (limit N M) H y (arc N M H src (.mark y)) (fun j=>arc N.up M.up H.up src.up (.port index j))
theorem second_ok (F:CNF (Fin n)) (N M H y:Term d) (l:Label d) (v:Fin d→ℕ)
    (nn:N.eval v=n) (mm:M.eval v=F.length) (hh:H.eval v=total F)
    (x z:Vertex n F.length (total F)) (lx:l.means v x) (target:y.eval v=(ids _ _ _ z).val):
    (second N M H y l).holds F v ↔ (table F).arc x z:=by
  apply chosen F (limit N M) H y _ _ v ((table F).arc x) z
    (show (limit N M).eval v=n+F.length+3 by change N.eval v+M.eval v+3=_;rw [nn,mm]) hh target
  · intro j eq;exact source F N M H v nn mm hh l (.mark y) x (mark j) lx eq
  · intro p j
    exact source F N.up M.up H.up _ ((Term.lifted ..).trans nn) ((Term.lifted ..).trans mm) ((Term.lifted ..).trans hh)
      l.up (.port index j) x (port p j) (raised v l p.val x lx) ⟨index_value ..,rfl⟩
def matrix (N M H x y:Term d):Query d:=
  choose (limit N M) H x (second N M H y (.mark x)) (fun j=>second N.up M.up H.up y.up (.port index j))
theorem read_ (F:CNF (Fin n)) (N M H x y:Term d) (v:Fin d→ℕ)
    (nn:N.eval v=n) (mm:M.eval v=F.length) (hh:H.eval v=total F)
    (i j:Fin (GlobalParityHamiltonianHard.N n F.length (total F))) (xx:x.eval v=i.val) (yy:y.eval v=j.val):
    (matrix N M H x y).holds F v ↔ host (table F) i j=true:=by
  let e:=ids n F.length (total F);let a:=e.symm i;let b:=e.symm j
  have at_ (k:Fin (GlobalParityHamiltonianHard.N n F.length (total F))):k.val=(e (e.symm k)).val:=(congrArg Fin.val (e.apply_symm_apply k)).symm
  change _↔decide ((table F).arc a b)=true;rw [decide_eq_true_eq]
  apply chosen F (limit N M) H x _ _ v (fun u=>(table F).arc u b) a
    (show (limit N M).eval v=n+F.length+3 by change N.eval v+M.eval v+3=_;rw [nn,mm]) hh (xx.trans (at_ i))
  · intro k eq;exact second_ok F N M H y (.mark x) v nn mm hh (mark k) b eq (yy.trans (at_ j))
  · intro p k;exact second_ok F N.up M.up H.up y.up (.port index k) (extend v p.val) ((Term.lifted ..).trans nn) ((Term.lifted ..).trans mm)
      ((Term.lifted ..).trans hh) (port p k) b ⟨index_value ..,rfl⟩ ((Term.lifted ..).trans (yy.trans (at_ j)))
#print axioms read_
end Paper7.GlobalParitySourceAddress
