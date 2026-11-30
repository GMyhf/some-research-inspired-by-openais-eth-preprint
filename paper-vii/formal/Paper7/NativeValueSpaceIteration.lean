import Paper7.NativeValueSpaceOracle
import Paper7.MainUniformRowArgumentFile

/-! A possibly exponential number of bounded-width file updates shares
the same physical work tapes. The stopping bit is emitted by the update
machine. No unary iteration counter is given to the controller. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceFile
open NativeDfsControl NativeDfsControl.Files NormalBarrier CircuitLanguages CircuitLanguages.Preparation
open scoped BigOperators

theorem iterate {α:Type} (s out:α→Files.Word) (n:α→ℕ) (state:α→ℕ→Files.Word)
    (hn:∀a,0<n a) (B e:ℕ) (bound:∀a j,j≤n a→(state a j).length≤B*((s a).length+1)^e)
    (boot:Prints s (fun a=>state a 0)) (finish:Prints (fun a=>state a (n a)) out)
    (advance:Runs (TraceClock.from_ n state) (TraceClock.into n state)):Runs s out:=by
  obtain ⟨f,pos,D,o,C,c,work⟩:=trace advance
  let total:=fun a=>1+∑j:Fin (n a),f ⟨a,j⟩
  have all_:TraceClock.Runs (TraceClock.from_ n state) (TraceClock.into n state) (fun p=>total p.1):=by
    refine ⟨D,o,C,c,fun p=>?_⟩
    have each_:f p≤total p.1:=(Finset.single_le_sum (f:=fun j:Fin (n p.1)=>f ⟨p.1,j⟩)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ p.2)).trans (Nat.le_add_left _ 1)
    obtain ⟨u,le,ok⟩:=work p;exact ⟨u,le.trans (Nat.mul_le_mul_right _ each_),ok⟩
  exact from_trace (TraceClock.repeated s out n total state hn (fun a=>by simp [total]) B e bound boot finish all_)

end Paper7.NativeValueOracle.SpaceFile
namespace Paper7.NativeValueOracle.SpaceCount
open CircuitEncoding.Code
open scoped BigOperators
variable {α:Type} (N:α→ℕ) (test:Padding.Var N→Bool)
def cycles (a:α):ℕ:=2^(N a)
def draw (a:α) (j:ℕ):Padding.Var N:=⟨a,FiniteThreshold.digits (N a) j⟩
def subtotal (a:α) (j:ℕ):ℕ:=∑i:Fin j,if test (draw N a i.val) then 1 else 0
theorem next (a:α) (j:ℕ):subtotal N test a (j+1)=subtotal N test a j+(if test (draw N a j) then 1 else 0):=by
  unfold subtotal;rw [Fin.sum_univ_castSucc];rfl
theorem small (a:α) (j:ℕ):subtotal N test a j≤j:=by
  induction j with
  | zero=>simp [subtotal]
  | succ j ih=>rw [next];split <;>omega
def witnesses (a:α):ℕ:=Nat.card {y:Fin (N a)→Bool//test ⟨a,y⟩=true}
theorem all_draws (a:α):subtotal N test a (cycles N a)=witnesses N test a:=by
  let e:Fin (cycles N a)≃(Fin (N a)→Bool):=
    {toFun:=fun i=>FiniteThreshold.digits (N a) i.val
     invFun:=fun w=>⟨FiniteThreshold.number w,FiniteThreshold.number_lt w⟩
     left_inv:=fun i=>Fin.ext (FiniteThreshold.number_digits _ _ i.isLt)
     right_inv:=fun w=>FiniteThreshold.number_injective _ (FiniteThreshold.number_digits _ _ (FiniteThreshold.number_lt w))}
  let f:=fun (y:Fin (N a)→Bool)=>if test ⟨a,y⟩ then 1 else 0
  have sum_:(∑i:Fin (cycles N a),f (e i))=∑y,f y:=Fintype.sum_equiv e _ _ (fun _=>rfl)
  unfold subtotal;change (∑i:Fin (cycles N a),f (e i))=_;rw [sum_]
  unfold witnesses;rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [f,Finset.sum_boole]
end Paper7.NativeValueOracle.SpaceCount
#print axioms Paper7.NativeValueOracle.SpaceFile.iterate
#print axioms Paper7.NativeValueOracle.SpaceCount.all_draws
