import Paper7.NativeBooleanBankSources
import Paper7.NativeArithmeticRelative

/-! Complete arithmetic evaluation from the actual original Boolean
input cells, including every fan-out copy and public zero word. -/
namespace Paper7.NativeBoolean.Evaluation
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision
open NativeArithmeticFile

def base (n : ℕ):=18*(n+1)
def count (n g : ℕ):=base n+g
def raw (w n g : ℕ):=g*span w (count n g)
def bank (w n g : ℕ):=raw w n g+n
def workspace (w n g : ℕ):=bank w n g+count n g*w

def program (w n g : ℕ) : List Row:=
  initializeRows w (bankSources (raw w n g) n) (bank w n g)++
    codeRows w (count n g) (bank w n g) (workspace w n g) g 0 (base n)

theorem original (w n : ℕ) (ps : List Op) (x : Fin n→Bool) (m : ℤ→Bool)
    (valid : NativeBoolean.Valid (base n) ps)
    (loaded : view m 0 (file (count n ps.length) (absolute w (base n) ps)).length=
      file (count n ps.length) (absolute w (base n) ps))
    (input : ∀i : Fin n,m (raw w n ps.length+i.val)=x i) :
    view (Interpreter.rows 0 m (program w n ps.length))
      (bank w n ps.length+(count n ps.length-1)*w) w=
      encode w (NativeBoolean.run ps (initial (R:=Word w) (inputPorts n) x) 0) := by
  let B:=base n
  let G:=ps.length
  let Q:=count n G
  let K:=bank w n G
  let D:=workspace w n G
  let r:=initial (R:=Word w) (inputPorts n) x
  let s:=fun j=>r (B-1-j)
  let first:=initializeRows w (bankSources (raw w n G) n) K
  let m':=Interpreter.rows 0 m first
  have positive : 0<B:=by dsimp [B,base];omega
  have source_len : (file Q (absolute w B ps)).length=raw w n G:=by
    rw [file_length,absolute_length]
    rfl
  have file_kept : view m' 0 (file Q (absolute w B ps)).length=file Q (absolute w B ps):=by
    apply (below_view m m' K 0 (file Q (absolute w B ps)).length ?_ ?_).trans loaded
    · intro j hj
      exact initialize_old w (bankSources (raw w n G) n) K m j hj
    · rw [source_len,Nat.zero_add]
      exact Nat.le_add_right _ _
  have actual_bank:=initialized_bank w (raw w n G) n K x m le_rfl input
  have state : StateAt w K B m' s:=by
    intro j hj
    have result:=actual_bank j hj
    rw [←bank_reverse (R:=Word w) n x j hj] at result
    exact result
  have result:=executes w Q K D B 0 (absolute w B ps) m' s
    (absolute_valid w B ps positive) (by rw [absolute_length];exact le_rfl)
    (by rw [absolute_length,Nat.zero_add];exact Nat.le_add_right _ _)
    le_rfl file_kept state (Q-1) (by rw [absolute_length];change base n+G-1<base n+G;dsimp [base];omega)
  rw [absolute_length] at result
  have output : NativeArithmeticFile.run B (absolute w B ps) s (Q-1)=NativeBoolean.run ps r 0 :=
    absolute_output w B ps r positive valid
  rw [output] at result
  simpa only [program,rows_append] using result

#print axioms original
end Paper7.NativeBoolean.Evaluation
