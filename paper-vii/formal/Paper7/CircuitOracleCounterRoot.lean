import Paper7.CircuitOracleCounterAssembly
import Paper7.WordMultiTapeCounterBounds
import Paper7.CircuitLanguageRoot

/-! Integral odd differences compute the least square root by consuming
one unit of the input per iteration. All boundary copies and origin
tests are assembled finite counter instructions. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.SquareCounter
open WordSimulation.MultiTape.CounterCode
open WordSimulation.MultiTape.CounterCode.Stmt

def next (s : ℕ×ℕ) : ℕ×ℕ := if s.2=0 then (s.1+1,2*s.1) else (s.1,s.2-1)
def track : ℕ→ℕ×ℕ
  | 0 => (0,0)
  | n+1 => next (track n)

theorem invariant (n : ℕ) :
    (track n).1^2=n+(track n).2 ∧ (∀d,d<(track n).1 → d^2<n) ∧ (track n).1≤n := by
  induction n with
  | zero => simp [track]
  | succ n ih =>
    obtain ⟨eq,least,le⟩ := ih
    by_cases exhausted : (track n).2=0
    · simp only [track,next,exhausted,if_true]
      refine ⟨by rw [exhausted,Nat.add_zero] at eq; nlinarith,?_,by omega⟩
      intro d small
      have dd : d≤(track n).1 := by omega
      have h := Nat.pow_le_pow_left dd 2
      omega
    · simp only [track,next,if_neg exhausted]
      refine ⟨by omega,fun d h => (least d h).trans_le (by omega),by omega⟩

theorem root (n : ℕ) : (track n).1=Fields.root 1 n := by
  obtain ⟨eq,least,_⟩ := invariant n
  obtain ⟨existsRoot,smallest⟩ := Fields.minima 1 n
  change n≤(Fields.root 1 n)^2 at existsRoot
  change ∀d,n≤d^2 → Fields.root 1 n≤d at smallest
  apply Nat.le_antisymm
  · by_contra! lt
    have h := least _ lt
    omega
  · exact smallest _ (by omega)

abbrev Registers := Fin 10
abbrev Tape := Store Bool 10

def frame (s : Tape) (n e left : ℕ) : Tape := {s with reg:=fun j =>
  if j=1 then n else if j=2 then e else if j=3 then left else if j=4 then 2*e else if j=5 then 0 else s.reg j}

def boundary : Stmt Bool 10 := .seq (.inc 2) (.seq (copyAdd 4 3 5) (.seq (.inc 4) (.inc 4)))
def body : Stmt Bool 10 := .seq (.cond 3 boundary (.dec 3)) (.dec 1)
def code : Stmt Bool 10 := .loop 1 body

theorem zero_step (s : Tape) (j e : ℕ) :
    Does body (frame s (j+1) e 0) (14*e+7) (frame s j (e+1) (2*e)) := by
  let t := frame s (j+1) e 0
  let a := t.set 2 (t.reg 2+1)
  let b := a.set 3 (a.reg 3+a.reg 4)
  let c := b.set 4 (b.reg 4+1)
  let d := c.set 4 (c.reg 4+1)
  have A : Does (.inc 2) t 1 a := Does.inc _ _
  have B : Does (copyAdd 4 3 5) a (7*a.reg 4+2) b :=
    copied a _ _ _ (by decide) (by decide) (by decide) (by simp [a,t,frame,Store.set,update])
  have C : Does (.inc 4) b 1 c := Does.inc _ _
  have D : Does (.inc 4) c 1 d := Does.inc _ _
  have E : Does (.dec 1) d 1 (d.set 1 (d.reg 1-1)) := Does.dec _ _
  have h := Does.seq (Does.yes (i:=3) (b:=.dec 3) (show t.reg 3=0 by rfl)
    (Does.seq A (Does.seq B (Does.seq C D)))) E
  have costs : 1+(1+(7*a.reg 4+2+(1+1)))+1=14*e+7 := by
    change 1+(1+(7*(2*e)+2+(1+1)))+1=14*e+7
    omega
  have last : d.set 1 (d.reg 1-1)=frame s j (e+1) (2*e) := by
    apply Store.extensional
    · intro z
      fin_cases z <;> simp +decide [a,b,c,d,t,frame,Store.set,update,Nat.mul_add]
    · rfl
  simpa only [costs,last,body,boundary] using h

theorem live_step (s : Tape) (j e left : ℕ) (positive : left≠0) :
    Does body (frame s (j+1) e left) 3 (frame s j e (left-1)) := by
  let t := frame s (j+1) e left
  let u := t.set 3 (t.reg 3-1)
  have A : Does (.dec 3) t 1 u := Does.dec _ _
  have B : Does (.dec 1) u 1 (u.set 1 (u.reg 1-1)) := Does.dec _ _
  have h := Does.seq (Does.no (a:=boundary) (show t.reg 3≠0 from positive) A) B
  have last : u.set 1 (u.reg 1-1)=frame s j e (left-1) := by
    apply Store.extensional
    · intro z
      fin_cases z <;> simp +decide [u,t,frame,Store.set,update]
    · rfl
  simpa only [body,last] using h

theorem counted (s : Tape) (n : ℕ) :
    ∃t≤(14*n+8)*n+1,Does code (frame s n 0 0) t (frame s 0 (Fields.root 1 n) (track n).2) := by
  let path := fun j => frame s j (track (n-j)).1 (track (n-j)).2
  have advance (j : ℕ) (bound : j<n) : ∃t≤14*n+7, Does body (path (j+1)) t (path j) := by
    have step : n-j=(n-(j+1))+1 := by omega
    let z := track (n-(j+1))
    change ∃t≤14*n+7,Does body (frame s (j+1) z.1 z.2) t (frame s j (track (n-j)).1 (track (n-j)).2)
    rw [step,track]
    change ∃t≤14*n+7,Does body (frame s (j+1) z.1 z.2) t (frame s j (next z).1 (next z).2)
    by_cases h : z.2=0
    · have le : z.1≤n := (invariant (n-(j+1))).2.2.trans (Nat.sub_le ..)
      simp only [next,h,if_true]
      exact ⟨_,by omega,zero_step ..⟩
    · simp only [next,if_neg h]
      exact ⟨3,by omega,live_step _ _ _ _ h⟩
  obtain ⟨t,le,h⟩ := bounded_countdown (1:Registers) body path n (14*n+7) (fun _ _ => rfl) advance
  refine ⟨t,by simpa only [show 1+(14*n+7)=14*n+8 by omega] using le,?_⟩
  simpa [path,track,root,code] using h

end Paper7.CircuitLanguages.Relativized.Counter.SquareCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.SquareCounter.counted
