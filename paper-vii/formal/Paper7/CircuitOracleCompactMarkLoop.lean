import Paper7.CircuitOracleCompactMarkRun

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Preparation Control WordSimulation.MultiTape CounterCode.Stmt

def running (i : Fin 13) (s : Snap 13):=!(s.zero i)
def looking (s : Snap 13):=s.value

theorem register (i : Fin 13) (x : ReductionLanguages.Input) (l o : Word) (s : Bank):
    guardAt (running i) x (state l o s)=(!decide (registers s i=0)):=rfl
theorem look (l tail old : Word) (b : Bool) (s : Bank):
    guardAt looking (Fields.word (l++b::tail)) (state l old s)=b:=by
  change RawWriter.sourceCell (Fields.word (l++b::tail)) (l.length:ℤ) 0=b
  exact (Tagged.at_first ..).1

theorem finish {guard : Snap r→Bool} {P : Piece r} {x : ReductionLanguages.Input} {A : Word→Bool} {s : Data r}
    (h : guardAt guard x s=false):Runs (loopPiece guard P) x A s s 0:=by
  refine ⟨top P.phases,0,le_rfl,rfl,?_⟩
  change (looping guard P.code).fetch (top P.phases) _=_
  rw [head_op,if_neg]
  simpa only [Bool.not_eq_true] using h

theorem again {g : Snap r→Bool} {P : Piece r} {x : ReductionLanguages.Input} {A : Word→Bool}
    {s u v : Data r} {T U : ℕ} (on : guardAt g x s=true) (p : Runs P x A s u T)
    (rest : Runs (loopPiece g P) x A u v U):Runs (loopPiece g P) x A s v (T+2+U):=by
  obtain ⟨a,ha,next⟩:=one_round g P x A s u T on p
  obtain ⟨i,b,hb,later,stop⟩:=rest
  refine ⟨i,a+b,by omega,?_,stop⟩
  change steps (looping g P.code) x A (s.atPC (top P.phases)) (a+b)=_
  rw [add_steps,next];exact later

theorem ended (i : Fin 13) (P : Piece 13) (s : Bank) (h:registers s i=0):
    Reads (loopPiece (running i) P) [] s s [] 0:=by
  intro l tail o A
  simp only [List.append_nil,List.nil_append]
  exact finish (by rw [register,h];rfl)

theorem iter {P : Piece 13} {xs ys a b : Word} {s u v : Bank} {T U : ℕ} (i : Fin 13) (on:registers s i≠0)
    (p : Reads P xs s u a T) (rest : Reads (loopPiece (running i) P) ys u v b U):
    Reads (loopPiece (running i) P) (xs++ys) s v (a++b) (T+2+U):=by
  intro l tail old A
  have first:=p l (ys++tail) old A
  have last:=rest (l++xs) tail (old++a) A
  simp only [List.append_assoc] at first last ⊢
  exact again (by rw [register];simp [on]) first last

theorem select {P Q : Piece 13} {b : Bool} {xs a : Word} {s v : Bank} {T : ℕ}
    (p : Reads (if b then P else Q) (b::xs) s v a T):Reads (choose looking P Q) (b::xs) s v a (1+T):=by
  intro l tail old A
  cases b with
  | false=>exact chosen_no _ _ _ _ _ _ _ (look l (xs++tail) old false s) (p l tail old A)
  | true=>exact chosen_yes _ _ _ _ _ _ _ (look l (xs++tail) old true s) (p l tail old A)

theorem arith (c : CounterCode.Stmt Bool 13) (s t : Bank) (T : ℕ)
    (run_ : ∀o : Word,Does c ⟨registers s,o⟩ T ⟨registers t,o⟩):Reads (.arith c) [] s t [] T:=by
  intro l tail old A;simp only [List.nil_append,List.append_nil]
  exact run_arith _ _ _ (run_ old)

def idle:Piece 13:=.write []
theorem waited (s : Bank):Reads idle [] s s [] 1:=by
  intro l tail o A;simpa only [List.append_nil,List.nil_append] using run_write [] (Fields.word (l++tail)) A (state l o s)
end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.iter
