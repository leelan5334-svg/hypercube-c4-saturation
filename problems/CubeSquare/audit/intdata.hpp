// Minimal, strict reader for this project's integer-only JSON certificates.
// Reject duplicate keys, floats, string escapes and out-of-range integers.
#pragma once
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using I=std::int64_t;
using std::array;
using std::vector;
using std::string;
using std::map;
using std::pair;
using std::to_string;
using std::cout;
using std::cerr;
constexpr I INF=std::numeric_limits<I>::max();
static void test(bool v, const string& why) {if(!v)throw std::runtime_error(why);}
struct Json {
    char tag='?';I num=0;
    string txt;
    vector<Json> list;
    map<string,Json> obj;
    const Json& operator[](const string& name)const{return obj.at(name);}
    const Json& operator[](size_t t)const{return list.at(t);}
    I get()const{test(tag=='n',"expected integer");return num;}
    vector<I> row()const{
        vector<I> v;test(tag=='['&&!list.empty(),"empty vector");
        for(const auto& x:list)v.push_back(x.get());
        return v;
    }
};
struct Reader {
    string s;size_t p=0;
    explicit Reader(const char* file) {
        std::ifstream in(file,std::ios::binary);test(bool(in),"input not found");
        s=string(std::istreambuf_iterator<char>(in),std::istreambuf_iterator<char>());
    }
    void spaces(){while(p<s.size()&&std::isspace(static_cast<unsigned char>(s[p])))p++;}
    char peek(){spaces();return s.at(p);}
    char pop(){char c=peek();p++;return c;}
    string word(){
        test(pop()=='"',"expected string");size_t i=p;
        while(s.at(p)!='"'){test(s[p]>=32 && s[p]!='\\',"bad literal");p++;}
        return s.substr(i,p++-i);
    }
    Json parse(){
        Json z;z.tag=peek();
        if(z.tag=='{'){
            pop();if(peek()=='}'){pop();return z;}
            while(true){
                string k=word();test(pop()==':',"bad key");
                auto next=parse();
                test(z.obj.emplace(k,std::move(next)).second,"duplicate property");
                char c=pop();if(c=='}')break;test(c==',',"missing object comma");
            }
        } else if(z.tag=='['){
            pop();if(peek()==']'){pop();return z;}
            while(true){z.list.push_back(parse());char c=pop();if(c==']')break;test(c==',',"missing array comma");}
        } else if(z.tag=='"'){z.txt=word();}
        else {
            size_t i=p;if(s.at(p)=='-')p++;
            size_t j=p;
            while(p<s.size()&&s[p]>='0'&&s[p]<='9')p++;
            test(p>j && (p==j+1 || s[j]!='0'),"expected decimal integer");
            z.tag='n';z.num=std::stoll(s.substr(i,p-i));
        }
        return z;
    }
    Json all(){auto z=parse();spaces();test(p==s.size(),"trailing bytes");return z;}
};
static I inner(const vector<I>& v,const vector<I>& w) {
    if(v.empty()||w.empty())return 0;
    test(v.size()==w.size()&&v.size()<=256,"vector size mismatch");
    I total=0;
    for(size_t j=0;j<v.size();j++){
        test(-40000000<=v[j]&&v[j]<=40000000&&-40000000<=w[j]&&w[j]<=40000000,"component outside supported range");
        total+=v[j]*w[j];
    }
    return total;
}
static int bit(int v,int k){return (v>>k)&1;}
static int ones(unsigned v){int n=0;for(;v;v&=v-1)n++;return n;}
