import Paper7.CircuitBlocksReplayParameters

namespace Paper7.CircuitBlocks.PackedReplay
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

abbrev Body (k n:ℕ):=∀d,(Fin k→Term d)→(Fin n→Term d)→Family d
def unfoldCode:(n:ℕ)→{k:ℕ}→Term k→Term k→Body k n→Family k
  | 0,k,_,_,body=>body k Term.var Fin.elim0
  | n+1,k,base,c,body=>pair base c (unfoldCode n base.up.up (col k)
      (fun d old ys=>body d (fun i=>old i.castSucc.castSucc) (Fin.cons (old (Fin.last k).castSucc) ys)))

theorem unpacked (n:ℕ) {k:ℕ} (base c:Term k) (body:Body k n) (v:Fin k→ℕ) (y:Fin n→ℕ) (rs:List Row)
    (small:∀i,y i<base.eval v) (encoded:c.eval v=code (base.eval v) n y)
    (act:∀d (old:Fin k→Term d) (args:Fin n→Term d) (e:Fin d→ℕ),
      (∀i,(old i).eval e=v i)→(∀i,(args i).eval e=y i)→(body d old args).rows e=rs):
    (unfoldCode n base c body).rows v=rs:=by
  induction n generalizing k with
  | zero=>apply act k Term.var Fin.elim0 v (fun _=>rfl);intro i;exact i.elim0
  | succ n ih=>
    let a:=y 0;let ys:=fun z:Fin n=>y z.succ;let q:=code (base.eval v) n ys
    let e:=inside v a q
    let tail_:Body (k+2) n:=fun d old rest=>body d (fun i=>old i.castSucc.castSucc) (Fin.cons (old (Fin.last k).castSucc) rest)
    change (pair base c (unfoldCode n base.up.up (col k) tail_)).rows v=rs
    rw [pair_rows _ _ _ v a q (small 0) encoded]
    have b:base.up.up.eval e=base.eval v:=twice ..
    apply ih base.up.up (col k) tail_ e ys
    · intro i;rw [b];exact small i.succ
    · rw [co,b]
    · intro d old arg v' env eq
      apply act
      · intro i;exact (env i.castSucc.castSucc).trans (by simp only [e,inside,extend,Fin.lastCases_castSucc])
      · intro i;cases i using Fin.cases with
        | zero=>change (old (Fin.last k).castSucc).eval v'=a;exact (env _).trans (by simp only [e,inside,extend,Fin.lastCases_castSucc,Fin.lastCases_last])
        | succ i=>exact eq i

def reduced (F:Family n):Family 2:=unfoldCode n (.var 0) (.var 1) (fun _ _ args=>Family.Window.place F args (.constant 0))
def pairValues (B c:ℕ):Fin 2→ℕ:=![B,c]

theorem reduced_rows (F:Family n) (B:ℕ) (v:Fin n→ℕ) (small:∀i,v i<B):
    (reduced F).rows (pairValues B (code B n v))=F.rows v:=by
  let p:=pairValues B (code B n v)
  apply unpacked n (.var 0) (.var 1) _ p v (F.rows v) small rfl
  intro d _ args e _ inputs
  have ps:Family.Window.args args e=v:=funext inputs
  rw [Family.Window.source_rows,ps]
  change List.map (Flat.relocate (0+·)) (F.rows v)=F.rows v
  have same:Flat.relocate (0+·)=id:=by funext row;cases row;simp [Flat.relocate]
  rw [same,List.map_id]

end Paper7.CircuitBlocks.PackedReplay
#print axioms Paper7.CircuitBlocks.PackedReplay.reduced_rows

