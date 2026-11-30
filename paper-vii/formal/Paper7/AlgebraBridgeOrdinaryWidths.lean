import Paper7.AlgebraBridgeOrdinaryTiny
import Paper7.MainUniformTaylorInputs

/-! A uniform polynomial physical word width for the whole original
graph and all its induced children. The bound holds for all exact
path/tour counts and all factorial leaves, not only their residues. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

def width (n:ℕ):ℕ:=n*(n+2)+2

theorem width_positive (n:ℕ):0<width n:=by unfold width;omega

theorem width_large (n:ℕ):n+1<2^width n:=by
  have bound:n+1≤width n:=by unfold width;nlinarith
  exact bound.trans_lt (Nat.lt_two_pow_self)

theorem factorial_fits {m n k:ℕ} (sub:m≤n) (count:k≤m.factorial):k<2^width n:=by
  have base:n≤2^(n+2):=(Nat.le_add_right n 2).trans (Nat.lt_two_pow_self.le)
  have bound:k≤2^((n+2)*n):=by
    rw [pow_mul]
    exact ((count.trans (Nat.factorial_le sub)).trans (Nat.factorial_le_pow n)).trans
      (Nat.pow_le_pow_left base n)
  have power:2^((n+2)*n)<2^width n:=by
    apply Nat.pow_lt_pow_right (by decide:1<2)
    unfold width;nlinarith
  exact bound.trans_lt power

def reply (w:ℕ) (o:Option ℕ):Word:=
  o.isSome::NativeBinary.encode w ((o.getD 0):FinitePrecision.Word w)

theorem reply_length (w:ℕ) (o:Option ℕ):(reply w o).length=w+1:=by
  simp only [reply,List.length_cons,NativeBinary.encode_length]

structure Endpoint where
  total:ℕ
  query:ArcQuery
  bounded:query.graph.n≤total

namespace Endpoint
def raw (p:Endpoint):Word:=pair (tally p.total) p.query.raw

theorem total_file:N raw Endpoint.total:=(copy raw).computes.first
theorem dimension:N raw (fun p=>p.query.graph.n):=(copy raw).computes.second.first.first
theorem width_file:N raw (fun p=>width p.total):=
  plus (mul total_file (plus total_file (const raw 2))) (const raw 2)

theorem factorial_word:Words.Out raw (fun p=>width p.total)
    (fun p=>(((p.query.graph.n-2).factorial:ℕ):ℤ)):=
  Taylor.factorial raw (fun p=>width p.total) (fun p=>p.query.graph.n-2)
    (fun p=>width_positive p.total)
    (fun p=>(show p.query.graph.n-2+1≤p.total+1 by have:=p.bounded;omega).trans_lt (width_large p.total))
    width_file (minus dimension (const raw 2))

theorem zero_word:Computes raw
    (fun p=>NativeBinary.encode (width p.total) (0:FinitePrecision.Word (width p.total))):=by
  apply (Words.nat_word raw (fun p=>width p.total) (fun _=>0) (fun _=>Nat.two_pow_pos _) width_file (const raw 0)).congr
  intro p;simp

theorem none_reply:Computes raw (fun p=>reply (width p.total) none):=
  ((constant raw [false]).computes.append zero_word).congr (fun _=>by simp [reply])

theorem zero_reply:Computes raw (fun p=>reply (width p.total) (some 0)):=
  ((constant raw [true]).computes.append zero_word).congr (fun _=>by simp [reply])

theorem factorial_reply:Computes raw
    (fun p=>reply (width p.total) (some (p.query.graph.n-2).factorial)):=by
  apply ((constant raw [true]).computes.append factorial_word).congr
  intro p
  simp only [reply,Option.isSome_some,Option.getD_some,List.cons_append,List.nil_append,Int.cast_natCast]

theorem count_fits (p:Endpoint):
    (PermissionBridgeBrute.paths p.query.graph.edge p.query.first p.query.second).card<2^width p.total:=by
  apply factorial_fits p.bounded
  simpa only [Fintype.card_perm,Fintype.card_fin] using
    Finset.card_le_univ (PermissionBridgeBrute.paths p.query.graph.edge p.query.first p.query.second)

end Endpoint
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.factorial_word
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.count_fits
