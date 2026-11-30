import SharpFlowerApplyPositive

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (takeBit)

structure QueueSelect (k : ℕ) where
  q : QueueCodec k
  hp : 0<q.fuel
  hm : 0<q.M
  hn : 0<q.current.request.rawRows.normal.length
  dc : ℕ
  ds : Word
  doneFit : q.done_=pair (tally dc) ds

namespace QueueSelect
variable {k : ℕ}

def seed (x : QueueSelect k) : PreparedRank k := ⟨x.q.current,x.hp,x.hm,x.hn⟩
def yes (x : QueueSelect k) : Prop := x.seed.winner.branch
instance (x : QueueSelect k) : Decidable x.yes := inferInstanceAs (Decidable x.seed.winner.branch)

def positive (x : QueueSelect k) (h : x.yes) : ApplyPositive k := by
  let w:=WinnerRaw.ofWinner x.seed.winner h x.q.vars rfl
  exact ⟨w,x.q,rfl,rfl⟩

def leaf (x : QueueSelect k) : QueueLeafApply k := ⟨x.q,x.dc,x.ds,x.doneFit⟩

def joined (x : QueueSelect k) : Word := pair x.seed.winner.report x.q.source
def out (x : QueueSelect k) : Word :=
  if h : x.yes then (x.positive h).child.output else x.leaf.output

private theorem selected_tag (k : ℕ) :
    Prints (joined (k:=k)) (fun x=>decide x.yes::x.joined) := by
  let s := joined (k:=k)
  have r : Prints s (fun x=>x.seed.winner.report) := fst_ _ _
  have code : Prints s (fun x=>pair [decide x.yes]
      (if x.yes then pair (tally (x.seed.winner.fuel-1))
        (pair (bits (heart k x.seed.winner.hearth))
          (pair (tally x.seed.winner.digits.target) x.seed.winner.x.body)) else [])) := by
    apply r.congr
    intro x
    by_cases h:x.yes
    · have z : x.seed.winner.branch := h
      simp [WinnerBranch.report,h,z]
    · have z : ¬x.seed.winner.branch := h
      simp [WinnerBranch.report,h,z]
  exact code.first.append (copy s)

/-- A source-shaped queue report is dispatched on its actual occupied
decision bit; leaf applies the actual no-child update, while branch
runs both child bitmap constructions and exact source update. -/
theorem actual_apply_report (k : ℕ) :
    ∃ Z : Routine, ∃ A a B b : ℕ, ∃ T W : QueueSelect k→ℕ, ∀ x : QueueSelect k,
      let P := A*(x.joined.length+1)^a
      let Q := B*(x.joined.length+1)^b
      ∃ t≤P+1+Q+T x, Z.takes x.joined x.out t (max P (Q+W x)) := by
  obtain ⟨D,d,C,c,T,W,go⟩ := ApplyPositive.actual k
  obtain ⟨E,e,H,h,leaf⟩ := (QueueLeafApply.actual_apply k).returns
  let left : Routine := ⟨E,e⟩
  let right : Routine := ⟨D,d⟩
  have cases_ (x : QueueSelect k) :
      ∃ t W, (if decide x.yes then right else left).takes x.joined x.out t W := by
    by_cases h:x.yes
    · rw [if_pos (decide_eq_true h)]
      obtain ⟨t,ht,ret⟩ := go (x.positive h)
      exact ⟨t,_,by simpa only [out,dif_pos h] using ret⟩
    · rw [if_neg (fun t=>h (of_decide_eq_true t))]
      have not_ : ¬x.seed.winner.branch := h
      have eq : x.leaf.input=x.joined := by
        simp only [QueueLeafApply.input,QueueSelect.leaf,joined,WinnerBranch.report,if_neg not_]
      obtain ⟨t,ht,ret⟩ := leaf x.leaf
      exact ⟨t,t,by simpa only [out,dif_neg h,eq] using ret⟩
  choose time room have_ using cases_
  obtain ⟨R,B,b,step_⟩ := marked left right
  obtain ⟨Z,o,A,a,tag⟩ := forward (selected_tag k) R.device R.out
  refine ⟨⟨Z,o⟩,A,a,B,b,time,room,?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := step_ (decide x.yes) x.joined x.out (time x) (room x) (have_ x)
  obtain ⟨v,hv,out_⟩ := tag x (Fields.word x.out) u _ ret
  exact ⟨v,by omega,out_⟩

theorem actual_selector (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : QueueSelect k→ℕ, ∀ x : QueueSelect k,
      ∃ t≤T x, FileCall.Returns Z o (Fields.word x.q.source) (Fields.word x.joined) t (W x) := by
  obtain ⟨D,d,T,W,go⟩ := QueueCodec.actual_current k
  have wrap : Prints (fun x : QueueSelect k=>pair x.q.current.prepared x.q.source)
    (fun x=>x.q.current.prepared) := fst_ _ _
  obtain ⟨N,n,U,V,sel⟩ := PreparedRank.actual_classify k
  obtain ⟨R,r,C,c,run_⟩ := callback wrap ((fst_ (fun x : QueueSelect k=>x.seed.winner.report)
    (fun x=>pair x.q.current.prepared x.q.source)).both
      (snd_ (fun x : QueueSelect k=>x.seed.winner.report) (fun x=>pair x.q.current.prepared x.q.source)).second) N n
  obtain ⟨Z,o,B,b,ex⟩ := callback (copy (fun x : QueueSelect k=>x.q.source))
    (copy (fun x : QueueSelect k=>pair x.q.current.prepared x.q.source)) D d
  let P (x : QueueSelect k) := B*(x.q.source.length+x.q.current.prepared.length+1)^b
  let Q (x : QueueSelect k) := C*((pair x.q.current.prepared x.q.source).length+x.seed.winner.report.length+1)^c
  refine ⟨call Z o R,slot o r,fun x=>P x+T x.q+1+Q x+U x.seed,
    fun x=>max (P x+W x.q) (Q x+V x.seed),?_⟩
  intro x
  obtain ⟨u,hu,h₁⟩ := go x.q
  obtain ⟨v,hv,h₂⟩ := sel x.seed
  obtain ⟨t,ht,h₃⟩ := ex x u _ h₁
  obtain ⟨s,hs,h₄⟩ := run_ x v _ h₂
  obtain ⟨z,hz,res⟩ := FileCall.executed Z o R r _ _ _ t s _ _ h₃ h₄
  refine ⟨z,?_,res⟩
  change t≤P x+u at ht
  change s≤Q x+v at hs
  change z≤P x+T x.q+1+Q x+U x.seed
  omega
/-- Complete exact source-shaped queue transition for positive fuel and
a nonempty decoded current clause list. The machine both decides and
takes the original leaf or branch action in the same run. -/
theorem actual_step (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : QueueSelect k→ℕ,
      ∀ x : QueueSelect k,
        ∃ t≤T x, FileCall.Returns Z o (Fields.word x.q.source) (Fields.word x.out) t (W x) := by
  obtain ⟨D,d,T,W,go⟩ := actual_selector k
  obtain ⟨R,A,a,B,b,U,V,run_⟩ := actual_apply_report k
  let budget (x : QueueSelect k) := A*(x.joined.length+1)^a+1+B*(x.joined.length+1)^b+U x
  let room (x : QueueSelect k) := max (A*(x.joined.length+1)^a) (B*(x.joined.length+1)^b+V x)
  refine ⟨call D d R.device,slot d R.out,fun x=>T x+1+budget x,fun x=>max (W x) (room x),?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := go x
  obtain ⟨v,hv,decided⟩ := run_ x
  obtain ⟨z,hz,out_⟩ := FileCall.executed D d R.device R.out _ _ _ u v _ _ ret decided
  refine ⟨z,?_,out_⟩
  change v≤budget x at hv
  change z≤T x+1+budget x
  omega
end QueueSelect

#print axioms QueueSelect.actual_step
#print axioms QueueSelect.actual_apply_report
#print axioms QueueSelect.actual_selector
end ETHSharpOuter.SparseDfs.Flower


