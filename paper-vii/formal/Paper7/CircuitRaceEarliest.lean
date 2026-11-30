import Paper7.CircuitRaceRound

/-! The earliest actual halt is used only in the correctness and cost
proof. The race machine receives no clocks, winner, or transcript. Every
listed candidate must compute the same complete output on its own source. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Scratch.Map (media)
attribute [local instance] Classical.propDecidable

structure Portfolio (D:Decider) (o:Fin D.k) where
  inputs:List Word
  nonempty:inputs≠[]
  answer:Word
  workspace:ℕ
  valid:∀x∈inputs,∃t,FileCall.Returns D o (Fields.word x) (Fields.word answer) t workspace

def Portfolio.source {D:Decider} {o:Fin D.k} (p:Portfolio D o):Word:=media (id:Word→Word) p.inputs
def Portfolio.finished {D:Decider} {o:Fin D.k} (p:Portfolio D o) (t:ℕ):Prop:=
  ∃x∈p.inputs,D.stopped (run D.machine (D.initial (Fields.word x)) t)

theorem Portfolio.eventually {D:Decider} {o:Fin D.k} (p:Portfolio D o):∃t,p.finished t:=by
  obtain ⟨x,xs,eq⟩:=List.exists_cons_of_ne_nil p.nonempty
  have hx:x∈p.inputs:=by rw [eq];exact List.mem_cons_self
  obtain ⟨t,done⟩:=p.valid x hx
  exact ⟨t,x,hx,done.1⟩

def Portfolio.fastest {D:Decider} {o:Fin D.k} (p:Portfolio D o):ℕ:=Nat.find p.eventually

theorem Portfolio.le_halt {D:Decider} {o:Fin D.k} (p:Portfolio D o) (x:Word) (hx:x∈p.inputs) (t:ℕ)
    (halts:D.stopped (run D.machine (D.initial (Fields.word x)) t)):p.fastest≤t:=
  Nat.find_min' p.eventually ⟨x,hx,halts⟩

theorem Portfolio.before {D:Decider} {o:Fin D.k} (p:Portfolio D o) (t:ℕ) (early:t<p.fastest):
    chosen D o (snapshots D p.inputs t)=none:=by
  apply (chosen_none D o _).mpr
  intro s hs
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hs
  cases h:(Configuration.run D x t).done D with
  | false=>rfl
  | true=>
    have actual:=((Configuration.run_represents D x t).done D).mp h
    exact False.elim ((Nat.not_le_of_lt early) (p.le_halt x hx t actual))

theorem output_at_earlier_halt (D:Decider) (o:Fin D.k) (x y:Word) (t T W:ℕ)
    (actual:FileCall.Returns D o (Fields.word x) (Fields.word y) T W) (early:t≤T)
    (stopped:D.stopped (run D.machine (D.initial (Fields.word x)) t)):
    (Configuration.run D x t).output o=y:=by
  have eq:run D.machine (D.initial (Fields.word x)) T=run D.machine (D.initial (Fields.word x)) t:=by
    conv_lhs=>rw [←Nat.add_sub_of_le early,ReductionLanguages.run_add,stopped_padding D _ stopped]
  apply Configuration.output_correct o y (Configuration.run_represents D x t)
  · rw [←eq];exact actual.2.1
  · intro z b;rw [←eq];exact actual.2.2.1 z b

theorem Portfolio.winner {D:Decider} {o:Fin D.k} (p:Portfolio D o):
    chosen D o (snapshots D p.inputs p.fastest)=some p.answer:=by
  have any_:p.finished p.fastest:=Nat.find_spec p.eventually
  cases h:chosen D o (snapshots D p.inputs p.fastest) with
  | none=>
    obtain ⟨x,hx,stop⟩:=any_
    have no:=(chosen_none D o _).mp h (Configuration.run D x p.fastest) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have yes:=((Configuration.run_represents D x p.fastest).done D).mpr stop
    rw [yes] at no;cases no
  | some y=>
    obtain ⟨s,hs,done,out⟩:=chosen_some D o _ y h
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hs
    obtain ⟨T,ret⟩:=p.valid x hx
    have early:=p.le_halt x hx T ret.1
    have stopped:=((Configuration.run_represents D x p.fastest).done D).mp done
    have value:=output_at_earlier_halt D o x p.answer p.fastest T p.workspace ret early stopped
    rw [←out,value]

def frameSize (D:Decider) (N W:ℕ):ℕ:=2*D.q+1+D.k*(8*(N+2*W+1)+3)

theorem Portfolio.frame_bound {D:Decider} {o:Fin D.k} (p:Portfolio D o) (x:Word) (hx:x∈p.inputs)
    (t:ℕ) (early:t≤p.fastest):(Configuration.run D x t).file.length≤frameSize D p.source.length p.workspace:=by
  obtain ⟨T,ret⟩:=p.valid x hx
  have past:=p.le_halt x hx T ret.1
  have bound:=Configuration.run_size D x p.workspace t (fun j hj i=>ret.2.2.2 j (by omega) i)
  have length_:x.length≤p.source.length:=(MapFiles.media_inputs (id:Word→Word) p.inputs).2 x hx
  apply bound.trans
  unfold frameSize
  have :=Nat.mul_le_mul_left D.k (show 8*(x.length+2*p.workspace+1)+3≤8*(p.source.length+2*p.workspace+1)+3 by omega)
  omega

theorem selected_length (xs:List Cell):(PermissionExposedPairStream.selected xs).length≤xs.length:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change ((if a.1 then [a.2] else [])++PermissionExposedPairStream.selected xs).length≤xs.length+1
    rw [List.length_append]
    split <;>simp only [List.length_cons,List.length_nil] <;>omega

theorem word_member (f:Fin k→Word) (i:Fin k):(f i).length≤(words f).length:=by
  induction k with
  | zero=>exact Fin.elim0 i
  | succ k ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change (f 0).length≤(pair (f 0) (words (fun j=>f j.succ))).length
      rw [NativeDfsLeaf.Product.pair_size];omega
    · have tail:=ih (fun j=>f j.succ) j
      change (f j.succ).length≤(pair (f 0) (words (fun j=>f j.succ))).length
      rw [NativeDfsLeaf.Product.pair_size];omega

theorem Configuration.output_size (s:Configuration q k) (o:Fin k):(s.output o).length≤s.file.length:=by
  have small:=selected_length ((s.tapes o).now::(s.tapes o).right)
  have tape:(s.output o).length≤(s.tapes o).file.length:=by
    rw [Tape.file,NativeDfsLeaf.Product.pair_size,List.length_append,cells_length,cells_length]
    simp only [cell,List.length_cons,List.length_nil] at *
    exact (by change (s.output o).length≤(s.tapes o).right.length+1 at small;omega)
  have member:=word_member (fun i=>(s.tapes i).file) o
  rw [Configuration.file,NativeDfsLeaf.Product.pair_size]
  omega

theorem Portfolio.answer_bound {D:Decider} {o:Fin D.k} (p:Portfolio D o):
    p.answer.length≤frameSize D p.source.length p.workspace:=by
  obtain ⟨s,hs,_,value⟩:=chosen_some D o _ p.answer p.winner
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hs
  rw [←value]
  exact (Configuration.output_size _ o).trans (p.frame_bound x hx p.fastest le_rfl)

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.Portfolio.winner
#print axioms Paper7.CircuitRace.Portfolio.answer_bound
