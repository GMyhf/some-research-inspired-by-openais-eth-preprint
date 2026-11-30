import Paper7.QuantumSegmentGraph

/-! Every named gate port is paired with precisely one segment endpoint.
The inventory counts actual endpoints before and after consumption, so
the resulting network is bipartite and has exactly four edges per
two-wire gate, with all local degrees at most four. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumGates QuantumSegments QuantumFrontier QuantumCircuit
open scoped BigOperators
def hit (p:ℕ) (e:End):ℕ:=match e with | .boundary _=>0 | .port i=>if p=i then 1 else 0
def segmentCount (p:ℕ) (t:Tensor):ℕ:=match t with | .segment a b _=>hit p a+hit p b | .gate ..=>0
def gateCount (p:ℕ) (t:Tensor):ℕ:=match t with
  | .segment ..=>0
  | .gate r _=>hit p (.port (leftIn r))+hit p (.port (rightIn r))+hit p (.port (leftOut r))+hit p (.port (rightOut r))
def pending (p:ℕ) (F:Form n):ℕ:=∑j,hit p (F.start j)
def hits (f:Tensor→ℕ) (g:List Tensor):ℕ:=(g.map f).sum
theorem aggregate (f:Fin n→ℕ) (i j:Fin n) (ne:i≠j) (a b:ℕ):
    (∑k,set2 f i j a b k)+f i+f j=(∑k,f k)+a+b:=by
  let E:=(Finset.univ.erase i).erase j
  have j_:j∈Finset.univ.erase i:=Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ j⟩
  have off:(∑k∈E,set2 f i j a b k)=∑k∈E,f k:=by
    apply Finset.sum_congr rfl;intro k hk;obtain ⟨kj,hk⟩:=Finset.mem_erase.mp hk
    simp [set2,Function.update_of_ne kj,Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [←Finset.add_sum_erase Finset.univ (set2 f i j a b) (Finset.mem_univ i),
    ←Finset.add_sum_erase (Finset.univ.erase i) (set2 f i j a b) j_,
    ←Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),←Finset.add_sum_erase (Finset.univ.erase i) f j_,off]
  dsimp only [E];simp [set2,Function.update_of_ne ne];omega
theorem restored (F:Form n) (p r:ℕ) (i j:Fin n) (ne:i≠j):
    pending p (reset F r i j)+hit p (F.start i)+hit p (F.start j)=
      pending p F+hit p (.port (leftOut r))+hit p (.port (rightOut r)):=by
  let f:=fun j=>hit p (F.start j)
  have eq:(fun k=>hit p ((reset F r i j).start k))=set2 f i j (hit p (.port (leftOut r))) (hit p (.port (rightOut r))):=by
    funext k;simp only [reset,set2,Function.update_apply];split_ifs <;>rfl
  unfold pending;rw [eq];exact aggregate f i j ne _ _
theorem paired (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n) (p:ℕ):
    hits (segmentCount p) (compile gs r F y)=pending p F+hits (gateCount p) (compile gs r F y):=by
  induction gs generalizing r F with
  | nil=>simp [compile,finished,hits,List.map_ofFn,List.sum_ofFn,segmentCount,gateCount,hit,pending]
  | cons g gs ih=>
    cases g with
    | single i g=>exact ih r (push F i g)
    | double i j ne g=>
      have h:=ih (r+1) (reset F r i j);have k:=restored F p r i j ne
      simp only [compile,hits,List.map_cons,List.sum_cons,segmentCount,gateCount] at h ⊢;omega
theorem gate_cell (g:Double) (r p:ℕ):
    gateCount p (.gate r g)=if 4*r≤p ∧ p<4*(r+1) then 1 else 0:=by
  change (if p=4*r then 1 else 0)+(if p=4*r+1 then 1 else 0)+(if p=4*r+2 then 1 else 0)+(if p=4*r+3 then 1 else 0)=_
  split_ifs <;>omega
theorem inventory (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n) (p:ℕ):
    hits (gateCount p) (compile gs r F y)=if 4*r≤p ∧ p<4*(r+stages gs) then 1 else 0:=by
  induction gs generalizing r F with
  | nil=>simp [compile,finished,hits,List.map_ofFn,List.sum_ofFn,gateCount,stages]
  | cons g gs ih=>
    cases g with
    | single i g=>exact ih r (push F i g)
    | double i j ne g=>
      change 0+(0+(gateCount p (.gate r g)+hits (gateCount p) (compile gs (r+1) (reset F r i j) y)))=_
      rw [gate_cell,ih];simp only [stages];split_ifs <;>omega
theorem original (gs:List (Gate n)) (x y:Basis n) (p:ℕ):
    let g:=compile gs 0 (start x) y
    hits (gateCount p) g=(if p<4*doubles gs then 1 else 0) ∧ hits (segmentCount p) g=hits (gateCount p) g:=by
  dsimp only;rw [inventory,paired,inventory,stages_eq];simp [pending,start,hit]
def valence:Tensor→ℕ
  | .gate ..=>4
  | .segment a b _=>(match a with | .port _=>1 | _=>0)+(match b with | .port _=>1 | _=>0)
theorem degree (v:Tensor):valence v≤4:=by cases v with | gate=>exact le_rfl | segment a b m=>cases a <;>cases b <;>simp [valence]
#print axioms original
#print axioms degree
end Paper7.QuantumNetwork
end
