import SharpFlowerBitmapMember

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure BitmapLane (k : ℕ) where
  code : HeartRequest
  fit : code.code<(code.slots+1)^k
  rows : List (Finset (Fin code.slots))
  pos : 0<rows.length

namespace BitmapLane
variable {k : ℕ}
def input (x : BitmapLane k) : Word := pair x.code.input (records x.rows)
def query (x : BitmapLane k) : LaneQuery := ⟨x.code.slots,heart k x.code,x.rows,x.pos⟩
def output (x : BitmapLane k) : Word := [decide (heart k x.code∈x.rows)]

/-- Exact source bitmap semantics, including every code whose decoded
clause equals a stored row. There is no canonical-representative guard. -/
theorem source_lane (x : BitmapLane k) :
    x.output=[decide ((Finset.univ.filter (fun i : Fin x.code.slots =>
      ∃ j : Fin k, (finFunctionFinEquiv.symm ⟨x.code.code,x.fit⟩ j : Fin (x.code.slots+1))=i.castSucc))∈x.rows)] := by
  rw [output,←equivalent_heart k x.code x.fit]

theorem prepare (k : ℕ) : Prints (input (k:=k)) (fun x=>x.query.live 0) := by
  let s := input (k:=k)
  have p : Prints s (fun x=>x.code.input) := fst_ _ _
  have q : Prints s (fun x=>records x.rows) := snd_ _ _
  have decoded := p.then_ ((actual_heart_mask k).reindex BitmapLane.code)
  apply (decoded.both (q.both (constant s [false]))).congr
  intro x
  simp [LaneQuery.live,query,laneState]

theorem extract (k : ℕ) : Prints (fun x : BitmapLane k=>pair (x.query.live x.rows.length) x.input) output := by
  have p : Prints (fun x : BitmapLane k=>pair (x.query.live x.rows.length) x.input)
      (fun x=>x.query.live x.rows.length) := fst_ _ _
  apply p.second.second.congr
  intro x
  simp [query,output]

/-- Ordinary charged evaluation of one full formula bitmap lane at an
arbitrary physical code. It physically decodes the mask, compares
against all compact rows, and prints the Boolean membership only. -/
theorem actual_lane (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c A a K e : ℕ, ∀ x : BitmapLane k,
      let q := x.query
      let G := C*(x.input.length+(q.live x.rows.length).length+1)^c
      let F := K*((q.live 0).length+(q.live x.rows.length).length+1)^e
      let T := fun j=>A*((false::q.live j).length+1)^a
      ∃ t≤G+F+spent q.live T x.rows.length,
        FileCall.Returns Z o (Fields.word x.input) (Fields.word x.output) t
          (G+max F (spaceAt q.live T x.rows.length)) := by
  obtain ⟨D,d,A,a,K,e,go⟩ := actual_mask_membership
  obtain ⟨Z,o,C,c,run_⟩ := callback (prepare k) (extract k) D d
  refine ⟨Z,o,C,c,A,a,K,e,?_⟩
  intro x
  obtain ⟨t,ht,ret⟩ := go x.query
  obtain ⟨u,hu,out⟩ := run_ x t _ ret
  exact ⟨u,by
    change u≤C*(x.input.length+(x.query.live x.rows.length).length+1)^c+t at hu
    change t≤K*((x.query.live 0).length+(x.query.live x.rows.length).length+1)^e+
      spent x.query.live (fun j=>A*((false::x.query.live j).length+1)^a) x.rows.length at ht
    omega,out⟩

end BitmapLane
#print axioms BitmapLane.actual_lane
end ETHSharpOuter.SparseDfs.Flower

