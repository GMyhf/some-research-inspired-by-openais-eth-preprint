import Paper7.NormalBarrierSparseWalshCITapeDuplexFiles

/-! The scanner starts on one raw file and writes its constant short
protocol header onto fresh work cells. Rewinding and injecting the
current external source glyph cost a fixed number of real steps. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Duplex
open WordSimulation.MultiTape QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open QuotientRecovery.Collection.Stream (Worker)
open NativeDfsControl.Exchange
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
def box (a b c d:Bool) (s:Word):=Controller.source true (a::b::c::d::s)
theorem box_length (a b c d:Bool) (s:Word):10<(box a b c d s).length:=by
  rw [box,Controller.source_length];simp;omega

theorem boot_file (m:Worker) (x:Word) :
    Walk m (snapshot m 0 m.entry_ [] 0 x 0 [] 0) (snapshot m 11 m.entry_ boot 9 x 0 [] 0) 11 := by
  have h0:Walk m (snapshot m 0 m.entry_ [] 0 x 0 [] 0) (snapshot m 1 m.entry_ [true] 1 x 0 [] 0) 1:=
    micro m 0 m.entry_ _ 0 x 0 [] 0 {pc:=1,head:=2,set_:=some true} _ [] (by decide) rfl (extend [] true) rfl
  have h1:Walk m (snapshot m 1 m.entry_ [true] 1 x 0 [] 0) (snapshot m 2 m.entry_ [true,true] 2 x 0 [] 0) 1:=
    micro m 1 m.entry_ _ 1 x 0 [] 0 {pc:=2,head:=2,set_:=some true} _ [] (by decide) rfl (extend [true] true) rfl
  have h2:Walk m (snapshot m 2 m.entry_ [true,true] 2 x 0 [] 0) (snapshot m 3 m.entry_ [true,true,true] 3 x 0 [] 0) 1:=
    micro m 2 m.entry_ _ 2 x 0 [] 0 {pc:=3,head:=2,set_:=some true} _ [] (by decide) rfl (extend [true,true] true) rfl
  have h3:Walk m (snapshot m 3 m.entry_ [true,true,true] 3 x 0 [] 0) (snapshot m 4 m.entry_ [true,true,true,false] 4 x 0 [] 0) 1:=
    micro m 3 m.entry_ _ 3 x 0 [] 0 {pc:=4,head:=2,set_:=some false} _ [] (by decide) rfl (extend [true,true,true] false) rfl
  have h4:Walk m (snapshot m 4 m.entry_ [true,true,true,false] 4 x 0 [] 0) (snapshot m 5 m.entry_ [true,true,true,false,true] 5 x 0 [] 0) 1:=
    micro m 4 m.entry_ _ 4 x 0 [] 0 {pc:=5,head:=2,set_:=some true} _ [] (by decide) rfl (extend [true,true,true,false] true) rfl
  have h5:Walk m (snapshot m 5 m.entry_ [true,true,true,false,true] 5 x 0 [] 0) (snapshot m 6 m.entry_ [true,true,true,false,true,false] 6 x 0 [] 0) 1:=
    micro m 5 m.entry_ _ 5 x 0 [] 0 {pc:=6,head:=2,set_:=some false} _ [] (by decide) rfl (extend [true,true,true,false,true] false) rfl
  have h6:Walk m (snapshot m 6 m.entry_ [true,true,true,false,true,false] 6 x 0 [] 0) (snapshot m 7 m.entry_ [true,true,true,false,true,false,true] 7 x 0 [] 0) 1:=
    micro m 6 m.entry_ _ 6 x 0 [] 0 {pc:=7,head:=2,set_:=some true} _ [] (by decide) rfl (extend [true,true,true,false,true,false] true) rfl
  have h7:Walk m (snapshot m 7 m.entry_ [true,true,true,false,true,false,true] 7 x 0 [] 0) (snapshot m 8 m.entry_ [true,true,true,false,true,false,true,false] 8 x 0 [] 0) 1:=
    micro m 7 m.entry_ _ 7 x 0 [] 0 {pc:=8,head:=2,set_:=some false} _ [] (by decide) rfl (extend [true,true,true,false,true,false,true] false) rfl
  have h8:Walk m (snapshot m 8 m.entry_ [true,true,true,false,true,false,true,false] 8 x 0 [] 0) (snapshot m 9 m.entry_ [true,true,true,false,true,false,true,false,true] 9 x 0 [] 0) 1:=
    micro m 8 m.entry_ _ 8 x 0 [] 0 {pc:=9,head:=2,set_:=some true} _ [] (by decide) rfl (extend [true,true,true,false,true,false,true,false] true) rfl
  have h9:Walk m (snapshot m 9 m.entry_ [true,true,true,false,true,false,true,false,true] 9 x 0 [] 0) (snapshot m 10 m.entry_ [true,true,true,false,true,false,true,false,true,false] 10 x 0 [] 0) 1:=
    micro m 9 m.entry_ _ 9 x 0 [] 0 {pc:=10,head:=2,set_:=some false} _ [] (by decide) rfl (extend [true,true,true,false,true,false,true,false,true] false) rfl
  have h10:Walk m (snapshot m 10 m.entry_ [true,true,true,false,true,false,true,false,true,false] 10 x 0 [] 0) (snapshot m 11 m.entry_ [true,true,true,false,true,false,true,false,true,false,false] 9 x 0 [] 0) 1:=
    micro m 10 m.entry_ _ 10 x 0 [] 0 {pc:=11,head:=0,set_:=some false} _ [] (by decide) rfl (extend [true,true,true,false,true,false,true,false,true,false] false) rfl
  exact trans h0 (trans h1 (trans h2 (trans h3 (trans h4 (trans h5 (trans h6 (trans h7 (trans h8 (trans h9 (h10))))))))))

theorem move (m:Worker) (ph next:Pc) (buf:Word) (p:ℤ) (x:Word) (i:ℤ) (y:Word) (j:ℤ) (h dx dy:Fin 3)
    (idle:ph≠19) (op:route ph (media buf p) (media x i) (media y j)=some {pc:=next,head:=h,take:=dx,give:=dy}):
    Walk m (snapshot m ph m.entry_ buf p x i y j)
      (snapshot m next m.entry_ buf (p+displacement h) x (i+displacement dx) y (j+displacement dy)) 1:=
  micro m ph m.entry_ buf p x i y j _ buf y idle op rfl rfl

theorem rewind_local (m:Worker) (ph next:Pc) (phases:ph=11 ∧ next=12 ∨ ph=18 ∧ next=19)
    (buf x y:Word) (i j:ℤ) (p:ℕ) (inside:p<buf.length):
    Walk m (snapshot m ph m.entry_ buf p x i y j) (snapshot m next m.entry_ buf 0 x i y j) (p+2) := by
  have back (n:ℕ) (jn:n<buf.length):Walk m (snapshot m ph m.entry_ buf n x i y j) (snapshot m ph m.entry_ buf ((n:ℤ)-1) x i y j) 1:=by
    have live:media buf n 1=true:=(Counter.at_cell (Fields.word buf) n jn).2
    have paths:ph≠19 ∧ route ph (media buf n) (media x i) (media y j)=some {pc:=ph,head:=0}:=by
      rcases phases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor
      all_goals first|decide|change (if media buf n 1 then _ else _)=_;rw [live];rfl
    have s:=move m ph ph buf n x i y j 0 1 1 paths.1 paths.2
    simpa only [show displacement (0:Fin 3)= -1 from rfl,show displacement (1:Fin 3)=0 from rfl,add_zero,sub_eq_add_neg] using s
  have turn:Walk m (snapshot m ph m.entry_ buf (-1) x i y j) (snapshot m next m.entry_ buf 0 x i y j) 1:=by
    have paths:ph≠19 ∧ route ph (media buf (-1)) (media x i) (media y j)=some {pc:=next,head:=2}:=by
      rcases phases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by decide,rfl⟩
    simpa only [show displacement (1:Fin 3)=0 from rfl,add_zero] using move m ph next buf (-1) x i y j 2 1 1 paths.1 paths.2
  induction p with
  | zero=>
    have first_:Walk m (snapshot m ph m.entry_ buf 0 x i y j) (snapshot m ph m.entry_ buf (-1) x i y j) 1:=by
      simpa only [Nat.cast_zero,zero_sub] using back 0 inside
    exact @trans m (snapshot m ph m.entry_ buf 0 x i y j) (snapshot m ph m.entry_ buf (-1) x i y j) (snapshot m next m.entry_ buf 0 x i y j) 1 1 first_ turn
  | succ p ih=>
    have first_:Walk m (snapshot m ph m.entry_ buf (p+1:ℕ) x i y j) (snapshot m ph m.entry_ buf p x i y j) 1:=by
      simpa using back (p+1) inside
    exact (show 1+(p+2)=p+1+2 by omega) ▸ @trans m (snapshot m ph m.entry_ buf (p+1:ℕ) x i y j) (snapshot m ph m.entry_ buf p x i y j) (snapshot m next m.entry_ buf 0 x i y j) 1 (p+2) first_ (ih (by omega))

theorem refresh (m:Worker) (a b c d:Bool) (s x y:Word) (i j:ℤ) :
    let u:=media x i 1
    let v:=media x i 0
    Walk m (snapshot m 12 m.entry_ (box a b c d s) 0 x i y j)
      (snapshot m 19 m.entry_ (box u v c d s) 0 x i y j) 12 := by
  let u:=media x i 1;let v:=media x i 0
  let A:=box a b c d s;let B:=box u b c d s;let C:=box u v c d s
  let state:=fun ph buf h=>snapshot m ph m.entry_ buf h x i y j
  have F (ph next:Pc) (z:Word) (h:ℤ) (np:ph≠19)
      (step_:route ph (media z h) (media x i) (media y j)=some {pc:=next,head:=2}):
      Walk m (state ph z h) (state next z (h+1)) 1:=by
    simpa only [state,show displacement (2:Fin 3)=1 from rfl,show displacement (1:Fin 3)=0 from rfl,add_zero] using move m ph next z h x i y j 2 1 1 np step_
  have a0:=F 12 13 A 0 (by decide) rfl
  have a1:=F 13 14 A 1 (by decide) rfl
  have a2:=F 14 15 A 2 (by decide) rfl
  have a3:Walk m (state 15 A 3) (state 16 B 4) 1:=by
    have ed:=micro m 15 m.entry_ A 3 x i y j {pc:=16,head:=2,set_:=some u} B y (by decide) rfl
      (replace_at [true,true,true] ([true,b,true,c,true,d]++Scratch.Map.pairs s++[false]) a u) rfl
    simpa only [state,show displacement (1:Fin 3)=0 from rfl,add_zero] using ed
  have a4:=F 16 17 B 4 (by decide) rfl
  have a5:Walk m (state 17 B 5) (state 18 C 4) 1:=by
    have ed:=micro m 17 m.entry_ B 5 x i y j {pc:=18,head:=0,set_:=some v} C y (by decide) rfl
      (replace_at [true,true,true,u,true] ([true,c,true,d]++Scratch.Map.pairs s++[false]) b v) rfl
    simpa only [state,show displacement (1:Fin 3)=0 from rfl,add_zero] using ed
  have last_:=rewind_local m 18 19 (Or.inr ⟨rfl,rfl⟩) C x y i j 4 (by change 4<(box u v c d s).length;have:=box_length u v c d s;omega)
  exact trans a0 (trans a1 (trans a2 (trans a3 (trans a4 (trans a5 last_)))))

end Paper7.NormalBarrier.SparseWalshCI.Duplex
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.refresh

