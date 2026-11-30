import Paper7.NormalBarrierSparseWalshCITapeDuplexPorts

/-! The finite scanner reads the four flags physically returned by the
worker. It can advance the input once and append one genuine output
bit. The final branch scans the emitted file back to its origin. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Duplex
open WordSimulation.MultiTape QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open QuotientRecovery.Collection.Stream (Worker localFile)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
def sent (a b:Bool) (y:Word):=if a then y++[b] else y
def advance (c:Bool):ℤ:=if c then 1 else 0
theorem sent_size (a b:Bool) (y:Word):(sent a b y).length≤y.length+1:=by cases a <;>simp [sent]

theorem respond (m:Worker) (r:Fin m.q→Bool) (a b c d:Bool) (s x y:Word) (i:ℤ)
    (halt:Repeat.fetch m.machine (localFile m r (box a b c d s) 0)=none):
    let buf:=box a b c d s
    Walk m (snapshot m 19 r buf 0 x i y y.length)
      (snapshot m 30 m.entry_ buf 9 x (i+advance c) (sent a b y) (sent a b y).length) 9 := by
  let buf:=box a b c d s
  let V:=fun ph r p i y=>snapshot m ph r buf p x i y y.length
  have flagA:media buf 3 0=a:=(Scratch.Map.raw_here [true,true,true] ([true,b,true,c,true,d]++Scratch.Map.pairs s++[false]) a).1
  have flagB:media buf 5 0=b:=(Scratch.Map.raw_here [true,true,true,a,true] ([true,c,true,d]++Scratch.Map.pairs s++[false]) b).1
  have flagC:media buf 7 0=c:=(Scratch.Map.raw_here [true,true,true,a,true,b,true] ([true,d]++Scratch.Map.pairs s++[false]) c).1
  have F (ph next:Pc) (p v:ℤ) (o:Word) (hp:ph≠19)
      (op:route ph (media buf p) (media x v) (media o o.length)=some {pc:=next,head:=2}):
      Walk m (V ph m.entry_ p v o) (V next m.entry_ (p+1) v o) 1:=by
    simpa only [V,show displacement (1:Fin 3)=0 from rfl,show displacement (2:Fin 3)=1 from rfl,add_zero] using
      move m ph next buf p x v o o.length 2 1 1 hp op
  have e0:Walk m (V 19 r 0 i y) (V 20 m.entry_ 1 i y) 1:=by
    have fire:=changed m 19 r buf 0 x i y y.length {pc:=20,head:=2} buf y (by
      dsimp only;change (match Repeat.fetch m.machine (localFile m r buf 0) with | some a=>_ | none=>_)=_
      rw [halt]) rfl rfl
    simpa only [V,show displacement (1:Fin 3)=0 from rfl,add_zero] using fire
  have e1:=F 20 21 1 i y (by decide) rfl
  have e2:=F 21 22 2 i y (by decide) rfl
  have middle:Walk m (V 22 m.entry_ 3 i y) (V 27 m.entry_ 6 i (sent a b y)) 3:=by
    cases a with
    | false=>
      have first:=F 22 24 3 i y (by decide) (by change some ({pc:=if media buf 3 0 then 23 else 24,head:=2}:Edit)=_;rw [flagA];rfl)
      exact trans first (trans (F 24 26 4 i y (by decide) rfl) (F 26 27 5 i y (by decide) rfl))
    | true=>
      have first:=F 22 23 3 i y (by decide) (by change some ({pc:=if media buf 3 0 then 23 else 24,head:=2}:Edit)=_;rw [flagA];rfl)
      have second:=F 23 25 4 i y (by decide) rfl
      have write_:Walk m (V 25 m.entry_ 5 i y) (V 27 m.entry_ 6 i (y++[b])) 1:=by
        have real:=micro m 25 m.entry_ buf 5 x i y y.length {pc:=27,head:=2,give:=2,send:=some b} buf (y++[b]) (by decide)
          (by change some ({pc:=27,head:=2,give:=2,send:=some (media buf 5 0)}:Edit)=_;rw [flagB]) rfl (extend y b)
        simpa only [V,show displacement (1:Fin 3)=0 from rfl,show displacement (2:Fin 3)=1 from rfl,add_zero,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] using real
      exact trans first (trans second write_)
  let out:=sent a b y
  have e6:=F 27 28 6 i out (by decide) rfl
  have e7:Walk m (V 28 m.entry_ 7 i out) (V 29 m.entry_ 8 (i+advance c) out) 1:=by
    let dr:Fin 3:=if c then 2 else 1
    have path:=move m 28 29 buf 7 x i out out.length 2 dr 1 (by decide)
      (by change some ({pc:=29,head:=2,take:=if media buf 7 0 then 2 else 1}:Edit)=_;rw [flagC])
    have eq_:displacement dr=advance c:=by cases c <;>rfl
    simpa only [V,eq_,show displacement (1:Fin 3)=0 from rfl,add_zero] using path
  have e8:=F 29 30 8 (i+advance c) out (by decide) rfl
  exact trans e0 (trans e1 (trans e2 (trans middle (trans e6 (trans e7 e8)))))

theorem resume (m:Worker) (a b c:Bool) (s x y:Word) (i:ℤ):
    let buf:=box a b c false s
    Walk m (snapshot m 30 m.entry_ buf 9 x i y y.length) (snapshot m 12 m.entry_ buf 0 x i y y.length) 11 := by
  let buf:=box a b c false s
  have flag:media buf 9 0=false:=(Scratch.Map.raw_here [true,true,true,a,true,b,true,c,true] (Scratch.Map.pairs s++[false]) false).1
  have turn:=move m 30 11 buf 9 x i y y.length 0 1 1 (by decide) (by
    change (if media buf 9 0 then _ else _)=_;rw [flag];rfl)
  have start:Walk m (snapshot m 30 m.entry_ buf 9 x i y y.length) (snapshot m 11 m.entry_ buf 8 x i y y.length) 1:=by
    simpa only [show displacement (1:Fin 3)=0 from rfl,add_zero] using turn
  exact trans start (rewind_local m 11 12 (Or.inl ⟨rfl,rfl⟩) buf x y i y.length 8 (by change 8<(box a b c false s).length;have:=box_length a b c false s;omega))

theorem rewind_output (m:Worker) (a b c:Bool) (s x y:Word) (i:ℤ):
    let buf:=box a b c true s
    Walk m (snapshot m 30 m.entry_ buf 9 x i y y.length) (snapshot m 32 m.entry_ buf 9 x i y 0) (y.length+2) := by
  let buf:=box a b c true s
  let V:=fun ph v=>snapshot m ph m.entry_ buf 9 x i y v
  have flag:media buf 9 0=true:=(Scratch.Map.raw_here [true,true,true,a,true,b,true,c,true] (Scratch.Map.pairs s++[false]) true).1
  have back (ph:Pc) (p:ℤ) (h:route ph (media buf 9) (media x i) (media y p)=some {pc:=31,give:=0}) (hp:ph≠19):
      Walk m (V ph p) (V 31 (p-1)) 1:=by
    simpa only [V,show displacement (1:Fin 3)=0 from rfl,show displacement (0:Fin 3)= -1 from rfl,add_zero,sub_eq_add_neg] using
      move m ph 31 buf 9 x i y p 1 1 0 hp h
  have start:=back 30 y.length (by change (if media buf 9 0 then _ else _)=_;rw [flag];rfl) (by decide)
  have sweep (n:ℕ) (hn:n≤y.length):Walk m (V 31 ((n:ℤ)-1)) (V 31 (-1)) n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      have live:media y n 1=true:=(Counter.at_cell (Fields.word y) n (by change n<y.length;omega)).2
      have first:=back 31 n (by change (if media y n 1 then _ else _)=_;rw [live];rfl) (by decide)
      rw [show ((n+1:ℕ):ℤ)-1=n by omega]
      exact (show 1+n=n+1 by omega) ▸ trans first (ih (by omega))
  have stop:Walk m (V 31 (-1)) (V 32 0) 1:=by
    simpa only [V,show displacement (1:Fin 3)=0 from rfl,add_zero] using move m 31 32 buf 9 x i y (-1) 1 1 2 (by decide) rfl
  exact (show 1+(y.length+1)=y.length+2 by omega) ▸ trans start (trans (sweep y.length le_rfl) stop)

end Paper7.NormalBarrier.SparseWalshCI.Duplex
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.respond
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.rewind_output

