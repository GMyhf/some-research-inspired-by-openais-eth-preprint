import SharpFlowerChildCodec

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

namespace WinnerRaw
variable {k : ℕ}

def childExport (x : WinnerRaw k) : ChildCodec k :=
  ⟨x.data.request.vars,x.w.x.M,x.w.fuel-1,
    x.children.a.acc x.children.a.rows.length,x.children.b.acc x.children.b.rows.length⟩

theorem positive_header (k : ℕ) :
    Prints (fun x : WinnerRaw k=>pair x.children.output x.input) (fun x=>x.childExport.input) := by
  let s := fun x : WinnerRaw k=>pair x.children.output x.input
  have new_ : Prints s (fun x=>x.children.output) := fst_ _ _
  have old : Prints s (fun x=>pair [true] (pair (tally (x.w.fuel-1))
      (pair (bits (heart k x.w.hearth)) (pair (tally x.w.digits.target) x.w.x.body)))) := by
    apply (snd_ (fun x : WinnerRaw k=>x.children.output) WinnerRaw.input).congr
    intro x
    simp only [WinnerRaw.input,WinnerBranch.report,if_pos x.yes]
  have body := old.second.second.second.second
  let two (x : WinnerRaw k) : WinnerCode := ⟨x.w.x.n,2,by decide⟩
  have maybe := (body.first.both (constant s (tally 2))).then_ (actual_winner_width.reindex two)
  have var_ : Prints s (fun x=>tally x.childExport.vars) := by
    apply maybe.congr
    intro x
    change tally (x.w.x.n/2)=tally x.data.request.vars
    rw [x.nEq]
    simp
  exact (var_.both body.second.first).both new_

/-- Actual positive control report to two bitmap child frames. Fuel was
decremented by the report; both physical output frames carry that value
and header exactly. This does not yet replace the whole queue record. -/
theorem actual_bitmap_children (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : WinnerRaw k→ℕ, ∀ x : WinnerRaw k,
      ∃ t≤T x, FileCall.Returns Z o (Fields.word x.input)
        (Fields.word x.childExport.output) t (W x) := by
  obtain ⟨D,d,T,W,go⟩ := actual_normalized_packets k
  obtain ⟨R,r,U,V,finish⟩ := ChildCodec.actual k
  have send : Prints (fun x : WinnerRaw k=>pair x.children.output x.input)
      (fun x=>x.childExport.input) := positive_header k
  let src := fun x : WinnerRaw k=>pair x.children.output x.input
  let res := fun x : WinnerRaw k=>x.childExport.output
  obtain ⟨F,f,A,a,cont⟩ := forward send R r
  obtain ⟨Z,o,B,b,run_⟩ := callback (copy (WinnerRaw.input (k:=k))) (copy src) D d
  let p (x : WinnerRaw k) := A*( (src x).length+1)^a
  let q (x : WinnerRaw k) := B*(x.input.length+x.children.output.length+1)^b
  refine ⟨call Z o F,slot o f,fun x=>q x+T x+1+p x+1+U x.childExport,
    fun x=>max (q x+W x) (max (p x) (V x.childExport)),?_⟩
  intro x
  obtain ⟨u,hu,cl⟩ := go x
  obtain ⟨v,hv,save⟩ := run_ x u (W x) cl
  obtain ⟨p_,hp,done_⟩ := finish x.childExport
  obtain ⟨q_,hq,route⟩ := cont x (Fields.word (res x)) p_ (V x.childExport) done_
  obtain ⟨s,hs,joined⟩ := FileCall.executed Z o F f _ _ _ v q_ _ _ save route
  refine ⟨s,?_,joined⟩
  change v≤q x+u at hv
  change q_≤p x+1+p_ at hq
  change s≤q x+T x+1+p x+1+U x.childExport
  omega

def source_decision (x : WinnerRaw k) : Word :=
  pair [true] (pair x.childExport.a.vector x.childExport.b.vector)

theorem decision_printer (k : ℕ) :
    Prints (fun x : WinnerRaw k=>x.childExport.output) source_decision := by
  let s := fun x : WinnerRaw k=>x.childExport.output
  have br : Prints s (fun x=>pair (childFrame x.childExport.fuel x.childExport.a.vector)
      (childFrame x.childExport.fuel x.childExport.b.vector)) := snd_ _ _
  exact (constant s [true]).both (br.first.second.both br.second.second)

end WinnerRaw
#print axioms WinnerRaw.actual_bitmap_children
end ETHSharpOuter.SparseDfs.Flower

