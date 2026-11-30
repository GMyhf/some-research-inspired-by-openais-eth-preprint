import Paper7.CircuitOracleCountHalve

/-! Compute the actual binary width of a changing count index.
Successive physical halvings append the unary width field and retain its
length for the subsequent most-significant-bit-first digit pass. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def slots (s : Tape) (w j : ℕ) (out : Word) : Tape := ⟨fun i=>if i=3 then w else if i=4 then j else
  if i=5 then 0 else s.reg i,out⟩
def stage (s : Tape) (v w j odd : ℕ) (out : Word) := frame (slots s w j out) v 0 odd

def dropLow : Stmt Bool 10 := .seq replaceHalf (clear 2)
def divFee (v : ℕ) := (5*v+1+(3*(v/2)+1))+(2*(v%2)+1)

theorem dropped (s : Tape) (v w j : ℕ) (out : Word) :
    Does dropLow (stage s v w j 0 out) (divFee v) (stage s (v/2) w j 0 out) := by
  let a := stage s (v/2) w j (v%2) out
  have C := cleared a (2:Fin 10)
  have end_ : a.set 2 0=stage s (v/2) w j 0 out := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,stage,slots,frame,Store.set,update]
    · rfl
  rw [end_] at C
  exact Does.seq (replaced (slots s w j out) v) C

theorem divFee_le (v : ℕ) : divFee v≤8*v+5 := by unfold divFee;omega

def widthBody : Stmt Bool 10 := .seq dropLow (.seq (.inc 3) (.emit true))
def measure : Stmt Bool 10 := .loop 0 widthBody

theorem rising (s : Tape) (v w j : ℕ) (out : Word) :
    Does widthBody (stage s v w j 0 out) (divFee v+2) (stage s (v/2) (w+1) j 0 (out++[true])) := by
  let a := stage s (v/2) w j 0 out
  let b := a.set 3 (a.reg 3+1)
  have I : Does (.inc 3) a 1 b := Does.inc ..
  have E : Does (.emit true) b 1 {b with out:=b.out++[true]} := Does.emit ..
  have eq : {b with out:=b.out++[true]}=stage s (v/2) (w+1) j 0 (out++[true]) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,stage,slots,frame,Store.set,update]
    · rfl
  rw [eq] at E
  exact Does.seq (dropped ..) (Does.seq I E)

def width (v : ℕ) := if v=0 then 0 else Fields.width v

theorem down (v : ℕ) (nz : v≠0) : width v=1+width (v/2) := by
  by_cases small : v<2
  · obtain rfl : v=1 := by omega
    decide
  · have hi : 2≤v := by omega
    have hz : v/2≠0 := by omega
    simp only [width,if_neg nz,if_neg hz,Fields.width]
    rw [Nat.log2_def v,if_pos hi];omega

theorem measured (s : Tape) (v w j : ℕ) (out : Word) :
    ∃t≤(8*v+9)*v+1, Does measure (stage s v w j 0 out) t
      (stage s 0 (w+width v) j 0 (out++List.replicate (width v) true)) := by
  induction v using Nat.strong_induction_on generalizing w out with
  | h v ih =>
    by_cases zero : v=0
    · subst v
      exact ⟨1,by simp,by simpa [width,measure] using (Does.stop (i:=(0:Fin 10)) (a:=widthBody)
        (s:=stage s 0 w j 0 out) rfl)⟩
    · have lt : v/2<v := by omega
      obtain ⟨t,bound,steps⟩ := ih (v/2) lt (w+1) (out++[true])
      have charge := divFee_le v
      have mono := Nat.mul_le_mul (show 8*(v/2)+9≤8*v+9 by omega) (show v/2≤v-1 by omega)
      have split : v-1+1=v := by omega
      have room : (8*v+9)*(v-1)+(8*v+9)=(8*v+9)*v := by rw [←Nat.mul_succ];exact congrArg (fun i=>(8*v+9)*i) split
      refine ⟨1+(divFee v+2)+t,by omega,?_⟩
      have path := Does.again (show (stage s v w j 0 out).reg 0≠0 from zero) (rising s v w j out) steps
      have ones : List.replicate (width v) true=true::List.replicate (width (v/2)) true := by
        rw [down v zero,Nat.add_comm 1,List.replicate_succ]
      rw [ones,down v zero]
      simpa [measure,List.append_assoc,Nat.add_assoc] using path

end Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.BinaryCounter.measured
