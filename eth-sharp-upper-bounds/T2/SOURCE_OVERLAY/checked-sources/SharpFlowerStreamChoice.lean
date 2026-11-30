import SharpFlowerStreamLeaf

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)

structure StreamChoice (k : ℕ) where
  x : PreparedRank k
  rest : Word
  addition : Addition
  tailFit : x.current.tail_=pair rest (mask addition.width addition.old)

namespace StreamChoice
variable {k : ℕ}
def lf (a : StreamChoice k) : StreamLeaf :=
  ⟨a.x.current.header,a.x.current.fuel,a.x.current.bitmap,a.rest,a.addition⟩
def source (a : StreamChoice k) : Word := a.lf.input
def retained (a : StreamChoice k) : Word := pair a.rest (mask a.addition.width a.addition.old)
def joined (a : StreamChoice k) : Word := pair a.x.winner.report a.source
def good (a : StreamChoice k) : Prop := a.x.winner.branch
instance (a : StreamChoice k) : Decidable a.good := inferInstanceAs (Decidable a.x.winner.branch)

def fork (a : StreamChoice k) (ok : a.good) : StreamFork k :=
  ⟨WinnerRaw.ofWinner a.x.winner ok a.x.current.vars rfl,a.rest,mask a.addition.width a.addition.old⟩
def output (a : StreamChoice k) : Word := if h:a.good then (a.fork h).output else a.lf.output

private theorem tag (k : ℕ) : Prints (joined (k:=k)) (fun a=>decide a.good::a.joined) := by
  let s := joined (k:=k)
  have t : Prints s (fun a=>a.x.winner.report) := fst_ _ _
  have b : Prints s (fun a=>pair [decide a.good] (if a.good then
    pair (tally (a.x.winner.fuel-1)) (pair (bits (heart k a.x.winner.hearth))
      (pair (tally a.x.winner.digits.target) a.x.winner.x.body)) else [])) := by
    apply t.congr
    intro a
    by_cases h:a.good
    · have z : a.x.winner.branch := h
      simp [WinnerBranch.report,h,z]
    · have z : ¬a.x.winner.branch := h
      simp [WinnerBranch.report,h,z]
  exact b.first.append (copy s)

/-- The actual report bit dispatches one real fork or leaf request on the
stack/count-only wire. Neither branch refers to a completed-list field. -/
theorem actual_dispatch (k : ℕ) :
    ∃ Z : Routine, ∃ C c B b : ℕ, ∃ T W : StreamChoice k→ℕ, ∀ a : StreamChoice k,
      let P := C*(a.joined.length+1)^c
      let Q := B*(a.joined.length+1)^b
      ∃ t≤P+1+Q+T a, Z.takes a.joined a.output t (max P (Q+W a)) := by
  obtain ⟨D,d,A,a,T,W,right_⟩ := StreamFork.actual_fork k
  let src := fun a : {a : StreamChoice k // a.good}=>a.1.joined
  have left : Prints src (fun a=>a.1.x.winner.report) := fst_ _ _
  have keep : Prints src (fun a=>a.1.source) := snd_ _ _
  have st : Prints src (fun a=>stateFile a.1.x.current.header
      (pair (childFrame a.1.x.current.fuel a.1.x.current.bitmap) a.1.rest)
      (mask a.1.addition.width a.1.addition.old)) := keep.then_ (dropOne _ _)
  have request : Prints src (fun a=>(a.1.fork a.2).input) :=
    left.both (st.second.first.second.both st.second.second)
  obtain ⟨R,r,G,g,ready⟩ := forward request D d
  let s := fun a : StreamChoice k=>a.joined
  have leaf_ : Prints s (fun a=>a.lf.output) :=
    (snd_ (fun a : StreamChoice k=>a.x.winner.report) source).then_ (StreamLeaf.actual_leaf_adapter.reindex lf)
  obtain ⟨L,l,H,h,leave⟩ := leaf_.returns
  let rt : Routine := ⟨R,r⟩
  let lt : Routine := ⟨L,l⟩
  have runs (x : StreamChoice k) : ∃ t W, (if decide x.good then rt else lt).takes x.joined x.output t W := by
    by_cases yes:x.good
    · rw [if_pos (decide_eq_true yes)]
      obtain ⟨u,_,ret⟩ := right_ (x.fork yes)
      obtain ⟨v,_,out⟩ := ready ⟨x,yes⟩ (Fields.word (x.fork yes).output) u _ ret
      exact ⟨v,_,by simpa only [Routine.takes,output,dif_pos yes,rt] using out⟩
    · rw [if_neg (fun h=>yes (of_decide_eq_true h))]
      obtain ⟨u,_,ret⟩ := leave x
      exact ⟨u,u,by simpa only [Routine.takes,output,dif_neg yes,lt] using ret⟩
  choose time room ok using runs
  obtain ⟨R,B,b,route⟩ := marked lt rt
  obtain ⟨D,d,C,c,head_⟩ := forward (tag k) R.device R.out
  refine ⟨⟨D,d⟩,C,c,B,b,time,room,?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := route (decide x.good) x.joined x.output (time x) (room x) (ok x)
  obtain ⟨v,hv,ans⟩ := head_ x (Fields.word x.output) u _ ret
  exact ⟨v,by omega,ans⟩

theorem source_extract (k : ℕ) :
    Prints (source (k:=k)) (fun x=>x.x.current.input) := by
  let s := source (k:=k)
  have w : Prints s (fun x=>stateFile x.x.current.header (pair x.x.current.frame x.rest)
      (mask x.addition.width x.addition.old)) := dropOne _ _
  apply (w.first.both (w.second.first.first.both (w.second.first.second.both w.second.second))).congr
  intro x
  simp only [CurrentCodec.input,x.tailFit]

/-- Decode the actual current bitmap frame and classify it using the
physical source selector, retaining the original stack/count wire for
the subsequent event application. -/
theorem actual_select (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : StreamChoice k→ℕ,
      ∀ x : StreamChoice k,
        ∃ t≤T x, FileCall.Returns Z o (Fields.word x.source) (Fields.word x.joined) t (W x) := by
  obtain ⟨D,A,a,B,b,J,j,time,room,_,go⟩ := CurrentCodec.actual_ingress k
  obtain ⟨P,p,C,c,decode⟩ := callback (source_extract k)
    (copy (fun x : StreamChoice k=>pair x.x.current.prepared x.source)) D.device D.out
  obtain ⟨R,r,T,W,sel⟩ := PreparedRank.actual_classify k
  let s := fun x : StreamChoice k=>pair x.x.current.prepared x.source
  let u := fun x : StreamChoice k=>x.x.winner.report
  obtain ⟨E,e,G,g,cla⟩ := callback (fst_ (fun x : StreamChoice k=>x.x.current.prepared) source)
    ((fst_ u s).both (snd_ u s).second) R r
  let decodeT (x : StreamChoice k) := C*(x.source.length+x.x.current.prepared.length+1)^c
  let P₁ (x : StreamChoice k) := A*(x.x.current.input.length+1)^a
  let P₂ (x : StreamChoice k) := B*(x.x.current.input.length+1)^b
  let classifyT (x : StreamChoice k) := G*((s x).length+(u x).length+1)^g
  refine ⟨call P p E,slot p e,
    fun x=>decodeT x+P₁ x+1+P₂ x+time x.x.current+1+classifyT x+T x.x,
    fun x=>max (decodeT x+max (P₁ x) (P₂ x+room x.x.current)) (classifyT x+W x.x),?_⟩
  intro x
  obtain ⟨u₁,hu₁,ret⟩ := go x.x.current
  obtain ⟨u₂,hu₂,ans⟩ := decode x u₁ _ ret
  obtain ⟨v₁,hv₁,r₁⟩ := sel x.x
  obtain ⟨v₂,hv₂,r₂⟩ := cla x v₁ _ r₁
  obtain ⟨z,hz,end_⟩ := FileCall.executed P p E e _ _ _ u₂ v₂ _ _ ans r₂
  refine ⟨z,?_,end_⟩
  change u₁≤P₁ x+1+P₂ x+time x.x.current at hu₁
  change u₂≤decodeT x+u₁ at hu₂
  change v₂≤classifyT x+v₁ at hv₂
  change z≤decodeT x+P₁ x+1+P₂ x+time x.x.current+1+classifyT x+T x.x
  omega

/-- Full positive current physical search into streaming event ABI. The
rest of the traversal retains no terminal history. -/
theorem actual_search (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : StreamChoice k→ℕ,
      ∀ x : StreamChoice k,
        ∃ t≤T x, FileCall.Returns Z o (Fields.word x.source) (Fields.word x.output) t (W x) := by
  obtain ⟨D,d,T,W,go⟩ := actual_select k
  obtain ⟨R,A,a,B,b,U,V,more⟩ := actual_dispatch k
  let cost (x : StreamChoice k) := A*(x.joined.length+1)^a+1+B*(x.joined.length+1)^b+U x
  let room (x : StreamChoice k) := max (A*(x.joined.length+1)^a) (B*(x.joined.length+1)^b+V x)
  refine ⟨call D d R.device,slot d R.out,fun x=>T x+1+cost x,fun x=>max (W x) (room x),?_⟩
  intro x
  obtain ⟨u,hu,x₁⟩ := go x
  obtain ⟨v,hv,x₂⟩ := more x
  obtain ⟨z,hz,ret⟩ := FileCall.executed D d R.device R.out _ _ _ u v _ _ x₁ x₂
  refine ⟨z,?_,ret⟩
  change v≤cost x at hv
  change z≤T x+1+cost x
  omega
end StreamChoice
#print axioms StreamChoice.actual_search
#print axioms StreamChoice.actual_dispatch
end ETHSharpOuter.SparseDfs.Flower

