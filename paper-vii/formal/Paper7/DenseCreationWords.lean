import Paper7.DenseOriginalKernelFile
import Paper7.DenseDirectDivisionFile
import Paper7.NativeDfsRootEmbedFile

/-! Normalize a canonical creation word once, and embed a separately
computed signed residue into the true extension power basis. The
working precision may exceed the input precision. -/
noncomputable section
namespace Paper7.DenseCreation
open FinitePrecision DenseMarginalFile NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf NativeDfsLeaf.RingFiles MainUniform MainUniform.Numbers
open NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBinary PermissionCoordinateInput MainReconstruction
open scoped Polynomial
attribute [local irreducible] Computes Prints

structure Window where
  p : ℕ
  b : ℕ
  w : ℕ
namespace Window
def head (u : Window) : Files.Word := tuple ![u.p,u.b,u.w]
def wide (u : Window) := u.p+u.b+u.w
def src (u : Window × ℤ) := pair u.1.head (scalar u.1.p u.2)
theorem exact_word : Computes src (fun u => scalar u.1.w (divided u.1.p u.1.b u.2)) := by
  let v := fun u : Window×ℤ => ![u.1.p,u.1.b,u.1.w]
  have c := (copy src).computes
  have arg (j : Fin 3) := c.first.then_ (tuple_field v j).computes
  have pad : N src (fun x => x.1.wide-x.1.p) := (plus (arg 1) (arg 2)).congr (fun x => congrArg tally (show x.1.b+x.1.w=x.1.wide-x.1.p by dsimp [wide];omega))
  have extended := (pad.both c.second).then_ (extend_file Window.p wide (by intro u;dsimp [wide];omega))
  let job := fun x : Window×ℤ => (x.1,lifted x.1.p x.2)
  have read := (((arg 1).both (arg 2)).both extended).then_
    ((window_file wide Window.b Window.w (by intro u;dsimp [wide];omega)).reindex job)
  apply read.congr
  intro x
  have low := ZMod.val_lt (x.2 : FinitePrecision.Word x.1.p)
  have bound : (x.2 : FinitePrecision.Word x.1.p).val < 2^x.1.wide :=
    low.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp [wide];omega))
  simp only [Function.comp_apply,job,divided,lifted,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt bound]

end Window

def cast_word (s w : ℕ) (z : ℤ) :
    (((z : FinitePrecision.Word w).val : ℕ) : Element s w 1) = (z : Element s w 1) := by
  let R := Element s w 1
  have zpow : (2:R)^w=0 := by
    let cast_ := AdjoinRoot.of ((Polynomial.X : (NativeWords.Word (AdjoinRoot (PermissionModulusLift.lifted s)) w)[X])^1)
    simpa only [map_pow,map_ofNat,map_zero] using congrArg cast_ (NativeWords.two_zero (AdjoinRoot (PermissionModulusLift.lifted s)) w)
  have zmod : ((z-((z : FinitePrecision.Word w).val:ℕ):ℤ) : FinitePrecision.Word w) = 0 := by simp
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^w)).mp zmod
  have h := congrArg (fun n : ℤ => (n:R)) hk
  push_cast at h
  rw [zpow,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

structure Scalar where
  s : ℕ
  w : ℕ
  z : ℤ
namespace Scalar
def file (u : Scalar) := pair (tuple ![u.s,u.w]) (DenseMarginalFile.scalar u.w u.z)
def probe (u : Scalar) : NativeDfsActive.Probe.Data := ⟨u.s,u.w,1,0,Nat.two_pow_pos _⟩

theorem ordinary : Prints file (fun u => RingFiles.block u.s u.w 1 (u.z : Element u.s u.w 1)) := by
  let v := fun u : Scalar => ![u.s,u.w]
  have c := copy file
  have get (j : Fin 2) := c.first.then_ (tuple_field v j)
  have point : Prints file (NativeDfsActive.Probe.Data.source ∘ probe) := by
    apply tuple_written file (NativeDfsActive.Probe.Data.v ∘ probe)
    intro j;fin_cases j
    · exact get 0
    · exact get 1
    · exact constant _ (tally 1)
    · exact constant _ []
  let coeffs_ := fun u : Scalar => fun _ : ℕ => (u.z : FinitePrecision.Word u.w)
  let hdr := fun u : Scalar => RootWord.dims u.w u.w 1 (n0 u.s+1)
  have deg_ := NativeValueOracle.Capped.totalize (plus (point.then_ (NativeDfsActive.Probe.field_n.reindex probe)).computes (const _ 1))
  have params (j : Fin 4) : Prints file (fun u => tally (hdr u j)) := by
    fin_cases j
    · exact get 1
    · exact get 1
    · exact constant _ (tally 1)
    · exact deg_
  have data_ : Prints file (fun u => words u.w 1 (coeffs_ u)) := by
    apply c.second.congr;intro u;simp [words,DenseMarginalFile.scalar,coeffs_]
  have ask := Files.frame file (by decide : 4≤252) hdr _ params data_
  obtain ⟨D,o,f,A,e,clock,emit⟩ := RootWord.ordinary
  apply ask.raw clock
  intro u
  let F := PermissionModulusLift.lifted u.s
  have printed := emit F (PermissionModulusLift.monic _) (n0 u.s) (real_degree _) u.w u.w 1 (coeffs_ u) le_rfl
  apply printed.trans
  have lift_ : RootWord.lift F u.w 1 (coeffs_ u) = (u.z:Element u.s u.w 1) := by
    rw [← cast_word u.s u.w u.z]
    simp only [RootWord.lift,JetEntrances.representative,Fin.sum_univ_one,Fin.val_zero,Polynomial.monomial_zero_left,
      coeffs_,takeJet]
    simp only [map_natCast]
  rw [lift_]
  exact congrArg (fun e => xBlock u.w 1 e
    (PermissionJetRingRegisters.array F (PermissionModulusLift.monic _) (real_degree _) (u.z:Element u.s u.w 1))) (dim u.s).symm

end Scalar
end Paper7.DenseCreation
#print axioms Paper7.DenseCreation.Window.exact_word
#print axioms Paper7.DenseCreation.Scalar.ordinary
