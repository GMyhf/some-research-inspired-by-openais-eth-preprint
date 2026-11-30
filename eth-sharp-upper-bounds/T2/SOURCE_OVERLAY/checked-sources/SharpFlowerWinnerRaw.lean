import SharpFlowerRawListsSem

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- Success-indexed bridge. The three wire equalities certify exact model
correspondence, not additional data on the ordinary machine input. -/
structure WinnerRaw (k : ℕ) where
  w : WinnerBranch k
  yes : w.branch
  data : SeededRaw
  nEq : w.x.n=2*data.request.vars
  bitsEq : data.request.input=bits (heart k w.hearth)
  targetEq : data.target=w.digits.target
  rowEq : records data.rows=records w.x.rows

namespace WinnerRaw
variable {k : ℕ}
private theorem cast_bits {n m : ℕ} (h : n=m) (F : Finset (Fin n)) :
    bits (h ▸ F : Finset (Fin m))=bits F := by subst m; rfl
private theorem cast_records {n m : ℕ} (h : n=m) (F : List (Finset (Fin n))) :
    records (h ▸ F : List (Finset (Fin m)))=records F := by subst m; rfl
private theorem cast_length {n m : ℕ} (h : n=m) (F : List (Finset (Fin n))) :
    (h ▸ F : List (Finset (Fin m))).length=F.length := by subst m; rfl

/-- Every selected branch on an even literal universe has the exact
corresponding raw collector input, with no extra availability premise. -/
def ofWinner (w : WinnerBranch k) (yes : w.branch) (v : ℕ) (h : w.x.n=2*v) : WinnerRaw k :=
  ⟨w,yes,⟨⟨v,h ▸ heart k w.hearth⟩,w.digits.target,h ▸ w.x.rows,
    by rw [cast_length];exact w.x.positive⟩,h,cast_bits h _,rfl,cast_records h _⟩

def input (x : WinnerRaw k) : Word := x.w.report
def output (x : WinnerRaw k) : Word :=
  pair (tally (x.w.fuel-1)) (x.data.scan.state x.data.scan.rows.length)

theorem decode_printer (k : ℕ) :
    Prints (input (k:=k)) (fun x=>x.data.input) := by
  let s := input (k:=k)
  have shape : Prints s (fun x=>pair [true] (pair (tally (x.w.fuel-1))
      (pair (bits (heart k x.w.hearth)) (pair (tally x.w.digits.target) x.w.x.body)))) := by
    apply (copy s).congr
    intro x
    simp only [s,input,WinnerBranch.report,if_pos x.yes]
  have heart_ := shape.second.second.first
  have width_ := shape.second.second.second.first
  have body := shape.second.second.second.second
  let two (x : WinnerRaw k) : WinnerCode := ⟨x.w.x.n,2,by decide⟩
  have numerals := (body.first.both (constant s (tally 2))).then_ (actual_winner_width.reindex two)
  have vars : Prints s (fun x=>tally x.data.request.vars) := by
    apply numerals.congr
    intro x
    change tally (x.w.x.n/2)=_
    rw [x.nEq]
    simp
  have rows := body.second.second.second
  exact (vars.both (heart_.both (width_.both rows))).congr (fun x=>by
    simp only [SeededRaw.input,x.bitsEq,x.targetEq,x.rowEq])

theorem fuel_printer (k : ℕ) :
    Prints (input (k:=k)) (fun x=>tally (x.w.fuel-1)) := by
  let s := input (k:=k)
  have shape : Prints s (fun x=>pair [true] (pair (tally (x.w.fuel-1))
      (pair (bits (heart k x.w.hearth)) (pair (tally x.w.digits.target) x.w.x.body)))) := by
    apply (copy s).congr
    intro x
    simp only [s,input,WinnerBranch.report,if_pos x.yes]
  exact shape.second.first

theorem fuel_exact (x : WinnerRaw k) : (x.w.fuel-1)+1=x.w.fuel ∧ x.w.fuel-1<x.w.fuel := by
  have := x.yes.1
  omega

/-- Cost-preserving, ordinary join from the actual positive winner report
into the physically seeded raw row collector. The old fuel is not
decremented again; the emitted strict child budget is retained. -/
theorem actual_join (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c B b A a K e : ℕ, ∀ x : WinnerRaw k,
      let y := x.data.scan
      let P := C*(x.input.length+(y.state y.rows.length).length+1)^c
      let Q := B*(x.data.input.length+1)^b
      let T := fun j=>A*((false::y.state j).length+1)^a
      let fixed := K*((y.state 0).length+(y.state y.rows.length).length+1)^e
      ∃ t≤P+Q+1+fixed+spent y.state T y.rows.length,
        FileCall.Returns Z o (Fields.word x.input) (Fields.word x.output) t
          (P+max Q (max fixed (spaceAt y.state T y.rows.length))) := by
  obtain ⟨D,d,B,b,A,a,K,e,go⟩ := actual_seeded_raw
  have post : Prints (fun x : WinnerRaw k=>pair (x.data.scan.state x.data.scan.rows.length) x.input) output := by
    have old : Prints (fun x : WinnerRaw k=>pair (x.data.scan.state x.data.scan.rows.length) x.input)
        (fun x=>x.input) := snd_ _ _
    have y : Prints (fun x : WinnerRaw k=>pair (x.data.scan.state x.data.scan.rows.length) x.input)
        (fun x=>x.data.scan.state x.data.scan.rows.length) := fst_ _ _
    exact (old.then_ (fuel_printer k)).both y
  obtain ⟨Z,o,C,c,r⟩ := callback (decode_printer k) post D d
  refine ⟨Z,o,C,c,B,b,A,a,K,e,?_⟩
  intro x
  obtain ⟨t,ht,ans⟩ := go x.data
  obtain ⟨u,hu,ret⟩ := r x t _ ans
  exact ⟨u,by omega,ret⟩

end WinnerRaw
#print axioms WinnerRaw.actual_join
end ETHSharpOuter.SparseDfs.Flower


