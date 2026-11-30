import Paper7.CircuitLanguageShortHeader
import Paper7.CircuitLanguageBoundedField

/-! Compare the digit-width declaration with the actual remaining
short-word span. The digit loop is always given the latter size, so a
malformed length cannot cause it to consume the candidate witness. -/
namespace Paper7.CircuitLanguages.Preparation.WidthCheck
open Relativized WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open ShortHeader
abbrev Tape := Store Bool 10

def frame (out : Word) (d l b err tmp : ℕ) : Tape :=
  ⟨fun i => if i=7 then tmp else shape d l b err i,out⟩

def body : Stmt Bool 10 := .seq (.dec 1) (.seq (.inc 7) (.cond 2 (.inc 3) (.dec 2)))
def check : Stmt Bool 10 := .seq (.loop 1 body)
  (.seq (.cond 2 .skip (.inc 3)) (.seq (clear 2) (move 7 2)))
def errors (l b err : ℕ) := err+(l-b)+(decide (l<b)).toNat

theorem one (out : Word) (d l b err tmp : ℕ) :
    Does body (frame out d (l+1) b err tmp) 4
      (frame out d l (b-1) (err+(decide (b=0)).toNat) (tmp+1)) := by
  let start := frame out d (l+1) b err tmp
  let a := start.set 1 (start.reg 1-1)
  let z := a.set 7 (a.reg 7+1)
  have D : Does (.dec 1) start 1 a := Does.dec .. 
  have I : Does (.inc 7) a 1 z := Does.inc .. 
  by_cases eq : b=0
  · have C : Does (.inc 3) z 1 (z.set 3 (z.reg 3+1)) := Does.inc .. 
    have done : z.set 3 (z.reg 3+1)=frame out d l (b-1) (err+(decide (b=0)).toNat) (tmp+1) := by
      apply Store.extensional
      · intro i;fin_cases i <;> simp +decide [eq,a,z,start,frame,shape,Store.set,update]
      · rfl
    exact done ▸ Does.seq D (Does.seq I (Does.yes (show z.reg 2=0 from eq) C))
  · have C : Does (.dec 2) z 1 (z.set 2 (z.reg 2-1)) := Does.dec .. 
    have done : z.set 2 (z.reg 2-1)=frame out d l (b-1) (err+(decide (b=0)).toNat) (tmp+1) := by
      apply Store.extensional
      · intro i;fin_cases i <;> simp +decide [eq,a,z,start,frame,shape,Store.set,update]
      · rfl
    exact done ▸ Does.seq D (Does.seq I (Does.no (show z.reg 2≠0 from eq) C))

theorem aligned (out : Word) (d l b err : ℕ) :
    ∃t≤8*l+2*b+5,Does check (⟨shape d l b err,out⟩ : Tape) t ⟨shape d 0 l (errors l b err),out⟩ := by
  let path := fun j => frame out d j (b-(l-j)) (err+(l-j-b)) (l-j)
  have step (j : ℕ) (sm : j<l) : Does body (path (j+1)) 4 (path j) := by
    let u := l-(j+1)
    have used : l-j=u+1 := by dsimp only [u];omega
    change Does body (frame out d (j+1) (b-u) (err+(u-b)) u) 4 (frame out d j (b-(l-j)) (err+(l-j-b)) (l-j))
    rw [used]
    have base := one out d j (b-u) (err+(u-b)) u
    by_cases gt : b≤u <;> simp [gt,show b-u=0 ↔ b≤u from Nat.sub_eq_zero_iff_le] at base <;>
      convert base using 2 <;> omega
  have looped := countdown (1:Fin 10) body path l 4 (fun _ _=>rfl) step
  have init : path l=⟨shape d l b err,out⟩ := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [path,frame,shape]
    · rfl
  let s := frame out d 0 (b-l) (err+(l-b)) l
  have L : Does (.loop 1 body) (⟨shape d l b err,out⟩ : Tape) (5*l+1) s := by simpa [init,path,s] using looped
  let m := frame out d 0 (b-l) (errors l b err) l
  have comp : Does (.cond 2 .skip (.inc 3)) s 2 m := by
    by_cases gt : l<b
    · have ne : s.reg 2≠0 := by change b-l≠0;omega
      have I : Does (.inc 3) s 1 (s.set 3 (s.reg 3+1)) := Does.inc .. 
      have eq : s.set 3 (s.reg 3+1)=m := by
        apply Store.extensional
        · intro i;fin_cases i <;> simp +decide [s,m,frame,shape,Store.set,update,errors,gt]
        · rfl
      exact eq ▸ Does.no ne I
    · have zero : s.reg 2=0 := by change b-l=0;omega
      have eq : s=m := by simp [s,m,errors,gt]
      exact eq ▸ Does.yes zero (Does.skip _)
  have C := cleared m (2:Fin 10)
  let a := m.set 2 0
  have M := Stmt.moved a (7:Fin 10) 2 (by decide)
  have done : (a.set 7 0).set 2 (a.reg 2+a.reg 7)=⟨shape d 0 l (errors l b err),out⟩ := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,m,frame,shape,Store.set,update]
    · rfl
  refine ⟨5*l+1+(2+(2*(b-l)+1+(3*l+1))),by omega,?_⟩
  exact done ▸ Does.seq L (Does.seq comp (Does.seq C M))

theorem clean (l b e : ℕ) : errors l b e=0 ↔ e=0 ∧ l=b := by
  by_cases h : l<b <;> simp [errors,h] <;> omega

end Paper7.CircuitLanguages.Preparation.WidthCheck
#print axioms Paper7.CircuitLanguages.Preparation.WidthCheck.aligned
