import Paper7.AlgebraPermissionHeavySurvivors
import Paper7.AlgebraPermissionRepairedPorts

/-! Greedy realization of the two heavy surviving signatures at the exact
two live copy positions of each repaired block. This attains the printed
floor (N-1)/(480 S), where S is the number of full word signatures. -/
namespace Paper7.PermissionHeavyQuads

open Finset CopyCuts HeavyWords SourceUnions PermissionHeavySurvivors
  PermissionRepairedPorts SixSelect SixSwitch
open scoped BigOperators Classical

def number (N W:ℕ):ℕ := (N-1)/(480*W)

theorem parameters {N W:ℕ} (wp:0<W) (room:480*W≤N-1) :
    number N W≤N/20 ∧ 6*number N W≤N ∧ N≤961*W*number N W ∧
    40*W*(6*number N W+2)<N-1 := by
  let k:=number N W
  have d:0<480*W:=by omega
  have bound:480*W*k≤N-1:=Nat.mul_div_le .. 
  have one:1≤k:=(Nat.le_div_iff_mul_le d).mpr (by omega)
  have wk : k≤W*k:=Nat.le_mul_of_pos_left k wp
  have other:W≤W*k:=Nat.le_mul_of_pos_right W one
  have rem:=Nat.mod_lt (N-1) d
  have eq:=Nat.mod_add_div (N-1) (480*W)
  change (N-1)%(480*W)+480*W*k=N-1 at eq
  have nn:N-1+1=N:=by omega
  change k≤N/20 ∧ 6*k≤N ∧ N≤961*W*k ∧ 40*W*(6*k+2)<N-1
  refine ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith only [bound,wk,nn]),
    by nlinarith only [bound,wk,nn],by nlinarith only [eq,rem,other,nn,wp],
    by nlinarith only [bound,room,wp]⟩

variable {N K u:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty (Fin K)]
  (S:Finset (Port N K)) (word:Port N K→Word u A)

theorem ordinary (C:ℕ) (mass:99*Fintype.card (Port N K)≤100*S.card)
    (cap:∀w,Fintype.card A^(u+1)*size word w≤C*Fintype.card (Port N K)) (balance:1000*C≤891*Fintype.card A)
    (room:480*Fintype.card A^(u+1)≤N-1) :
    let W:=Fintype.card A^(u+1)
    let k:=number N W
    ∃a b:Word u A,(∀i,a i≠b i) ∧ ∃fit:6*k≤N, ∃σ:Equiv.Perm (Fin N),∃marks:Fin k→PairRounding.Option (Fin K),
      ∀i v,pin fit σ marks i v∈S ∧ word (pin fit σ marks i v)=(if v then b else a) := by
  let W:=Fintype.card A^(u+1)
  let k:=number N W
  have wp:0<W:=pow_pos Fintype.card_pos _
  have ⟨_,fit,_,limit⟩:=parameters wp room
  have np:1<N:=by change 480*W≤N-1 at room;omega
  letI : Nonempty (CopyCuts.Edge N):=Fintype.card_pos_iff.mp (by rw [CopyCuts.edge_card];exact Nat.mul_pos (by omega) (by omega))
  obtain ⟨a,b,apart,aa,bb⟩:=pools S word C mass cap balance
  rw [CopyCuts.edge_card] at aa bb
  have enough (s:ℕ) (h:N*(N-1)≤20*W*s):2*(6*k+2)*N<s:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=20*W)
    calc
      _ = (40*W*(6*k+2))*N:=by ring
      _ < (N-1)*N:=Nat.mul_lt_mul_of_pos_right limit (by omega)
      _ ≤ _:=by simpa only [Nat.mul_comm N (N-1)] using h
  obtain ⟨T⟩:=SixSelect.layout k (pool S word a) (pool S word b) fit (enough _ aa) (enough _ bb)
  let σ:=realization fit T.port
  let labels(v:Bool):=if v then b else a
  have has (i:Fin k) (v:Bool) : SixPorts.endpoint fit σ (i,v)∈pool S word (labels v):=by
    have provided:∃e∈pool S word (labels v),e.val=(T.port (i,(tail v).castSucc),T.port (i,head v)):=by
      cases v
      · exact T.red i
      · exact T.blue i
    obtain ⟨e,h,eq⟩:=provided
    have loc:=(SixPorts.position fit σ i v)
    dsimp only [σ] at loc
    rw [realizes,realizes] at loc
    exact (Subtype.ext (loc.trans eq.symm)) ▸ h
  have copy (i:Fin k) (v:Bool) : ∃j,(SixPorts.endpoint fit σ (i,v),j)∈S ∧ word (SixPorts.endpoint fit σ (i,v),j)=labels v :=
    (mem_pool S word (labels v) _).mp (has i v)
  choose j hit using copy
  let marks (i:Fin k):PairRounding.Option (Fin K):=((j i false,j i true),false)
  refine ⟨a,b,apart,fit,σ,marks,fun i v=>?_⟩
  cases v
  · exact hit i false
  · exact hit i true

#print axioms parameters
#print axioms ordinary
end Paper7.PermissionHeavyQuads
