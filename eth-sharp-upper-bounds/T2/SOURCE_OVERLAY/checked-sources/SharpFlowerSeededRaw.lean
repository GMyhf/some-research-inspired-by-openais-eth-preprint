import SharpFlowerUnits

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure SeededRaw where
  request : UnitsRequest
  target : ℕ
  rows : List (Finset (Fin (2*request.vars)))
  positive : 0<rows.length

def SeededRaw.input (x : SeededRaw) : Word :=
  pair (tally x.request.vars) (pair x.request.input (pair (tally x.target) (records x.rows)))
def SeededRaw.scan (x : SeededRaw) : RawScan :=
  ⟨2*x.request.vars,x.request.H,x.target,x.rows,x.positive,x.request.units⟩

theorem seeded_boot : Prints SeededRaw.input (fun x=>x.scan.state 0) := by
  let s := SeededRaw.input
  have vars : Prints s (fun x=>tally x.request.vars) := fst_ _ _
  have tail_ : Prints s (fun x=>pair x.request.input (pair (tally x.target) (records x.rows))) := snd_ _ _
  have H := tail_.first
  have unit := (vars.both H).then_ (actual_flipped_units.reindex SeededRaw.request)
  have single := H.both (constant s [])
  apply (H.both (tail_.second.first.both (tail_.second.second.both (single.both unit)))).congr
  intro x
  rfl

/-- Both complete raw lists are collected from the heart, target and
parent rows. Neither the initial left-heart record nor the right
flipped units are supplied separately. -/
theorem actual_seeded_raw :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B b A a K e : ℕ, ∀ x : SeededRaw,
      let y := x.scan
      let P := B*(x.input.length+1)^b
      let T := fun j=>A*((false::y.state j).length+1)^a
      let fixed := K*((y.state 0).length+(y.state y.rows.length).length+1)^e
      ∃ t≤P+1+fixed+spent y.state T y.rows.length,
        FileCall.Returns Z o (Fields.word x.input) (Fields.word (y.state y.rows.length)) t
          (max P (max fixed (spaceAt y.state T y.rows.length))) := by
  obtain ⟨D,d,A,a,K,e,go⟩ := actual_raw_collector
  obtain ⟨Z,o,B,b,send⟩ := forward seeded_boot D d
  refine ⟨Z,o,B,b,A,a,K,e,?_⟩
  intro x
  obtain ⟨t,ht,r⟩ := go x.scan
  obtain ⟨u,hu,done_⟩ := send x _ t _ r
  exact ⟨u,by omega,done_⟩

#print axioms actual_seeded_raw
end ETHSharpOuter.SparseDfs.Flower

