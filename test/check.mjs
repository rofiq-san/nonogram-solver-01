// Verify solution.txt files against puzzle.txt clues. Usage: node test/check.mjs <inputDir> <outputDir> [minSolved]
import { readFileSync, readdirSync, existsSync } from 'node:fs';
import { join } from 'node:path';
const [inputDir, outputDir, minSolvedArg] = process.argv.slice(2);
const minSolved = Number(minSolvedArg ?? 6);
function clues(s){ const t=s.trim(); return t==='0'||t==='' ? [] : t.split(/\s+/).map(Number); }
function lineOk(cells, cl){
  const runs=[]; let n=0;
  for(const c of cells){ if(c==='#') n++; else if(n){ runs.push(n); n=0; } }
  if(n) runs.push(n);
  return runs.length===cl.length && runs.every((v,i)=>v===cl[i]);
}
let solved=0, total=0;
for(const id of readdirSync(inputDir).sort()){
  total++;
  const p=readFileSync(join(inputDir,id,'puzzle.txt'),'utf8').trim().split('\n');
  const [w,h]=p[0].trim().split(/\s+/).map(Number);
  const rows=p.slice(1,1+h).map(clues), cols=p.slice(1+h,1+h+w).map(clues);
  const out=join(outputDir,id,'solution.txt');
  if(!existsSync(out)){ console.log(id,'MISSING'); continue; }
  const grid=readFileSync(out,'utf8').trimEnd().split('\n');
  if(grid.length!==h || grid.some(r=>r.length!==w || /[^#.]/.test(r))){ console.log(id,'BAD FORMAT'); continue; }
  const okRows=rows.every((cl,i)=>lineOk([...grid[i]],cl));
  const okCols=cols.every((cl,j)=>lineOk(grid.map(r=>r[j]),cl));
  console.log(id, okRows&&okCols ? 'SOLVED' : 'unsolved');
  if(okRows&&okCols) solved++;
}
console.log(`solved ${solved}/${total}, minimum ${minSolved}`);
process.exit(solved>=minSolved ? 0 : 1);
